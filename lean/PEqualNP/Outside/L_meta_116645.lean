import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_116645.Contraction
open PEqualNP.CircuitLowerBounds
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool
def zdf (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def zdd (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, zdf base token, [])
def zbe (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
abbrev Bound := Nat × List Word × Nat × Word
def ze6 (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def zd6 (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if ze6 mask word then count + 1 else count) words
def z68 (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
theorem z9b (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp
def ze1 (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j
def zc3 (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask
def zea (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b
variable {mask : Nat} {target : Word}
def zf4 (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬zc3 mask w
def zf5 (mask word : Nat) : Prop := word &&& mask = word
theorem z7a {x w : Word} {ws : List Word} :
    x ∈ zbe w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [zbe]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: zbe w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem z47 {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (zbe w ws).Nodup := by
  induction ws with
  | nil => simp [zbe]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: zbe w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [z7a, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem z7b (w : Word) (ws : List Word) :
    (zbe w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [z7a]
theorem z92 {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
def ze5 (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w
theorem zd8 {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (ze5 save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem zbf (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ ze5 save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem zee {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (ze5 (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [ze5, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [ze5, hw, z92 nd, eq]
theorem zac {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (ze5 (decide (b ∈ U)) b (ze5 (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := zee nd eq
  rw [x] at h
  exact zee (zd8 nd _ _) h
theorem zec {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem z4c (base : List Word) (token : Nat) : (zdf base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then zdf ws (token >>> 1)
      else w :: zdf ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem zde (base : List Word) (S : Finset Word) :
    ∃ token < 2 ^ base.length, (zdf base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [zdf]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then zdf ws (code >>> 1)
        else w :: zdf ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem z62 {i : Nat} (mt : zf5 mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem zf9 (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem z67 (bank : List (BitVec rows)) (i : Nat) :
    z68 (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
abbrev zc0 (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m
def zeb (m : Word) (s : Finset (Word)) := s.filter (zc0 m)
def z9e (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m
theorem zfb {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (zeb m (insert a s)).card = (zeb m s).card + (if zc0 m a then 1 else 0) := by
  by_cases f : zc0 m a <;> simp [zeb,Finset.filter_insert,f,ha]
theorem flLe (m a : Word) (s : Finset (Word)) :
    (zeb m (insert a s)).card ≤ (zeb m s).card + (if zc0 m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [zfb old]
theorem zfd (m a : Word) (s : Finset (Word)) :
    z9e m (insert a s) = insert (a &&& m) (z9e m s) := Finset.image_insert ..
theorem zf7 {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem zd1 (m a b : Word) (d : Bool) :
    zea d a b &&& m = zea d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [zea, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem zfc {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    zc0 m (mask ^^^ a) ↔ zc0 m a := by
  unfold zc0
  rw [zf7 sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
def z63 (m : Word) (s : Finset (Word)) := insert 0 (insert m (z9e m s))
theorem z77 (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    zd6 mask words = (zeb mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : ze6 mask w = true ↔ zc0 mask w := by
      simp [ze6, zc0]
    change (if ze6 mask w then zd6 mask ws + 1 else zd6 mask ws) = _
    rw [List.toFinset_cons, zfb fresh, ih nd.2]
    by_cases h : zc0 mask w
    · simp [h, bool.mpr h]
    · have no : ze6 mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
abbrev zcd (rows : Nat) := Fin rows → Bool
def za9 (f : zcd rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem zd4 (f : zcd rows) (i : Fin rows) :
    (za9 f).getLsbD i.val = f i := by
  simp only [za9, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem zd3 (a b : zcd rows) :
    za9 (fun i => a i && b i) = za9 a &&& za9 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, zd4 a ⟨i, hi⟩, zd4 b ⟨i, hi⟩, zd4 _ ⟨i, hi⟩]
theorem ze3 (a b : zcd rows) :
    za9 (fun i => a i || b i) = za9 a ||| za9 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, zd4 a ⟨i, hi⟩, zd4 b ⟨i, hi⟩, zd4 _ ⟨i, hi⟩]
def zda (f : zcd rows) : Word := (za9 f).toNat
def zf2 (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  zda fun i => word.testBit (sourceIndex i).val
theorem zdb : zda (fun _ : Fin rows => false) = 0 := by
  have eq : za9 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [zd4 _ ⟨i, hi⟩]
    simp
  simp [zda, eq]
theorem zb4 (sourceIndex : Fin rows → Fin rows) : zf2 sourceIndex 0 = 0 := by
  simpa [zf2] using (zdb (rows := rows))
theorem zc5 (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    zf2 sourceIndex (a &&& b) = zf2 sourceIndex a &&& zf2 sourceIndex b := by
  simp only [zf2, Nat.testBit_and, zda, zd3, BitVec.toNat_and]
theorem zdc (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    zf2 sourceIndex (a ||| b) = zf2 sourceIndex a ||| zf2 sourceIndex b := by
  simp only [zf2, Nat.testBit_or, zda, ze3, BitVec.toNat_or]
theorem zc8 (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    zf2 sourceIndex (a ^^^ b) = zf2 sourceIndex a ^^^ zf2 sourceIndex b := by
  have eq : za9 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      za9 (fun i => a.testBit (sourceIndex i).val) ^^^
      za9 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, zd4 _ ⟨i, hi⟩, zd4 _ ⟨i, hi⟩, zd4 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [zf2, zda, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem zc6 (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (zf2 sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  zd4 _ i
theorem z65 (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (zf2 sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (za9 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem zc7 (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : zf5 (fullMask rows) a) (bb : zf5 (fullMask rows) b)
    (eq : zf2 sourceIndex a = zf2 sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [zc6, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
abbrev Witness := Word × Nat × Nat
def zb5 (w : Witness) : Word := w.1
def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def ze8 (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ zf2 select mask = mask ∧ zf2 select goal = goal
abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep
def zf0 (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def zcc (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem z6d : zcc (fun _ => 0) := by
  simp [zcc]
theorem za4 {f g : Word → Word} (hf : zcc f) (hg : zcc g) :
    zcc (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem z6c (mask n : Nat) : zcc (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem z53 (mask n : Nat) : zcc (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem z7e (move : WordMoveStep) : zcc (zf0 move) := by
  obtain ⟨left, right⟩ := move
  unfold zf0
  apply za4
  · induction left with
    | nil => exact z6d
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact za4 (z6c part count) ih
  · induction right with
    | nil => exact z6d
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact za4 (z53 part count) ih
def zef (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (zf0 step w)) move) w
theorem za3 : zcc id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem z6b {f g : Word → Word} (hf : zcc f) (hg : zcc g) :
    zcc (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem z7d (move : WordMove) : zcc (zef move) := by
  induction move with
  | nil => exact za3
  | cons op ops ih =>
    change zcc (fun w => zef ops (zf0 op w))
    exact z6b ih (z7e op)
def zb2 (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0
theorem z83 (select : Fin rows → Fin rows) : zcc (zf2 select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (zf2 select w).testBit ii.val = true ↔ _
    rw [zc6]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (zf2 select (2 ^ (select ii).val)).testBit ii.val = true
      rw [zc6, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (zf2 select (2^j)).testBit ii.val = true at bit
      rw [zc6, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [z65 _ _ _ (Nat.le_of_not_gt inside)]
    simp [z65 _ _ _ (Nat.le_of_not_gt inside)]
theorem z34 {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : zf5 (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      zef move (2 ^ i.val) = zf2 select (2 ^ i.val))
    {w : Word} (masked : zf5 mask w) : zef move w = zf2 select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [z7d, z83]
  have source {j : Nat} (bit : w.testBit j = true) :
      zef move (2^j) = zf2 select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem z9a {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      zf2 select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (zf2 select (2 ^ j.val)).testBit pos.val = _
    rw [zc6, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [z65 _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem z3c {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : zf5 (fullMask rows) mask)
    (gm : zf5 mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      zef move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : zef move mask = mask) (sameGoal : zef move goal = goal) :
    ze8 mask goal select ∧ ∀ w, zf5 mask w → zef move w = zf2 select w := by
  have agree {w : Word} (hw : zf5 mask w) : zef move w = zf2 select w :=
    z34 bm (fun i h => (basis i h).trans (z9a left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [zf5])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem zb0 {mask w : Word} (bm : zf5 (fullMask rows) mask)
    (bw : zf5 mask w) : zf5 (fullMask rows) w := by
  unfold zf5 at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem z5d {mask w : Word} {select : Fin rows → Fin rows}
    (same : zf2 select mask = mask) (hw : zf5 mask w) :
    zf5 mask (zf2 select w) := by
  unfold zf5 at *
  rw [← same, ← zc5, hw]
def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem z55 {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl
def z70 (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem z3e (words : List Word) (cont : List Word → Bool) :
    z70 words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => z70 ws (fun rest => cont (v :: rest))) = _
    rw [z55, ih]
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
def z90 (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws
theorem zb9 {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem z2e {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : z90 directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          z90 directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (z90 directed ws offP))))) = false at fail
    simp only [z55, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := zb9 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply zb9
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
abbrev DagSignals := Word × Word
def z6f (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem z3d (tags : List DagSignals) (use : List DagSignals → Bool) :
    z6f tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      z6f rest (fun tail => use ((up,down)::tail)))) = _
    simp only [z55, ih]
def zba (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem z58 {mask : Word} {ws : List Word} (ok : zba mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, zf5 mask w := by
  simp only [zba, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
theorem z3f (w : Word) (ws : List Word) :
    (zbe w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: zbe w ws).length = _
    split <;> simp [ih]
theorem z71 (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (ze5 keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [ze5]
theorem z64 {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, zf5 mask w) (i : Nat) : zf5 mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [zf5]
  | some w => exact all w (List.mem_of_getElem? h)
def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, ze8 mask goal select ∧
      ∀ w, zf5 mask w → zef m w = zf2 select w
abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)
def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray
def z21 {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      zef move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    zef move mask = mask ∧ zef move goal = goal
def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, zf5 mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
def ze2 (mask : Word) (move : WordMove) (word : Word) : Word :=
  zef move (word &&& mask)
def z57 (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (zef move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)
theorem z56 (mask : Word) (move : WordMove) : zcc (ze2 mask move) := by
  apply z6b (z7d move)
  simpa using z53 mask 0
theorem z74 (mask : Word) (move : WordMove) (i : Nat) :
    ze2 mask move (2 ^ i) = if mask.testBit i then zef move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [ze2, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [z7d]
    simp
theorem z22 {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
    (ok : z57 mask move n occupied = true) :
    (∀ j < n, ∀ b, (ze2 mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (ze2 mask move (2^j)).testBit b = true →
      (ze2 mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := zef move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (z57 mask move n))
      else z57 mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,z55] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : ze2 mask move (2^n) = 0 := by simp [z74,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,z55,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : ze2 mask move (2^n) = col := by simp [z74,active,col]
      have old {j b : Nat} (hj : j < n) (h : (ze2 mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c
theorem z75 {mask : Word} {move : WordMove} {width : Nat}
    (bounded : zf5 (fullMask width) mask) (checked : z57 mask move width 0 = true) :
    (∀ a b, ze2 mask move (a &&& b) = ze2 mask move a &&& ze2 mask move b) ∧
    (∀ a b, ze2 mask move (a ||| b) = ze2 mask move a ||| ze2 mask move b) ∧
    (∀ a b, ze2 mask move (a ^^^ b) = ze2 mask move a ^^^ ze2 mask move b) := by
  let f := ze2 mask move
  have lin := z56 mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [zf5,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,z74,zero] at a
    exact (z22 checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj
def zbd {rows : Nat} (bank : List (BitVec rows)) (g : Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | GateOp.or => args.foldr (· ||| ·) 0
  | GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : Gate) :
    List (BitVec rows) :=
  bank ++ [zbd bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem zd7 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem ze4 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem zbc {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : Gate)
    (hop : g.op ∈ ({GateOp.and,
      GateOp.or,
      GateOp.not} : Set GateOp)) :
    (zbd bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [zbd, GateOp.eval, zd7, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [zbd, GateOp.eval, ze4, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [zbd, GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and,
      GateOp.or,
      GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        zbc bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
def z88 (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, z68 mask bank a ∧ z68 mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
theorem z19 {mask : Nat} {bank : List Word} {w : Word}
    (av : z68 mask bank w) : z88 mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
def zd9 (mask word : Word) : Bool :=
  dagForceWord (word &&& mask) (fun v => v == 0 || v == mask)
theorem z96 (mask word : Word) : zd9 mask word = ze6 mask word := by
  simp [zd9, ze6, z55]
def zbb (mask : Word) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if zd9 mask word then count + 1 else count) words
theorem z78 (mask : Word) (words : List Word) : zbb mask words = zd6 mask words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    change (if zd9 mask w then zbb mask ws + 1 else zbb mask ws) =
      (if ze6 mask w then zd6 mask ws + 1 else zd6 mask ws)
    rw [z96, ih]
def z37 (target : Word) (bound : Bound) : Bool :=
  let (mask, _, _, goal) := bound
  (target &&& mask) == goal && goal != 0 && goal != mask
abbrev DagLinkList := Nat → List (Nat × Nat × Nat)
def za6 : List (Nat × Nat × Nat) → Nat → Option DagLink
  | [], _ => none
  | (tk, ds, au) :: rest, token =>
      if Nat.beq tk token then some (ds, au) else za6 rest token
def z38 (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun e _ next k =>
      dagForceWord e.1 (fun tk =>
        dagForceWord e.2.1 (fun ds =>
          dagForceWord e.2.2 (fun au =>
            next (fun rest => k ((tk, ds, au) :: rest)))))) ls) cont
theorem z1e (ls : List (Nat × Nat × Nat)) (cont : List (Nat × Nat × Nat) → Bool) :
    z38 ls cont = cont ls := by
  induction ls generalizing cont with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨tk, ds, au⟩ := e
    change dagForceWord tk (fun tk' => dagForceWord ds (fun ds' => dagForceWord au (fun au' =>
      z38 es (fun rest => cont ((tk', ds', au') :: rest))))) = _
    rw [z55, z55, z55, ih]
def z43 (bounds : Array Bound) (dataPacked cutBits : Nat) : Nat → Nat → List Bound
  | 0, _ => []
  | n + 1, pos =>
      match bounds[unpack dataPacked cutBits pos]? with
      | none => z43 bounds dataPacked cutBits n (pos + 1)
      | some b => b :: z43 bounds dataPacked cutBits n (pos + 1)
theorem z17 {bounds : Array Bound} {dataPacked cutBits : Nat} :
    ∀ cnt off b, b ∈ z43 bounds dataPacked cutBits cnt off → b ∈ bounds.toList := by
  intro cnt
  induction cnt with
  | zero => intro _ _ h; cases h
  | succ n ih =>
    intro off b h
    unfold z43 at h
    split at h
    · exact ih _ _ h
    next x hx =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)
      · exact ih _ _ h
def dagNodeBounds (bounds : Array Bound) (idxPacked dataPacked indexWidth sizeBits cutBits i : Nat) : List Bound :=
  let entry := unpack idxPacked indexWidth i
  z43 bounds dataPacked cutBits (entry &&& fullMask sizeBits) (entry >>> sizeBits)
theorem dagNodeBounds_mem {bounds : Array Bound} {idxPacked dataPacked indexWidth sizeBits cutBits i : Nat} :
    ∀ b ∈ dagNodeBounds bounds idxPacked dataPacked indexWidth sizeBits cutBits i, b ∈ bounds.toList :=
  fun b h => z17 _ _ b h
def ze7 (mask w : Word) : Word :=
  if w < mask ^^^ w then w else mask ^^^ w
theorem z50 (mask w : Word) : mask ^^^ (mask ^^^ w) = w := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem z81 (mask w : Word) : ze7 mask (mask ^^^ w) = ze7 mask w := by
  unfold ze7
  rw [z50]
  by_cases h : w < mask ^^^ w
  · have h' : ¬(mask ^^^ w < w) := Nat.lt_asymm h
    simp [h, h']
  · by_cases h' : mask ^^^ w < w
    · simp [h, h']
    · have eq : w = mask ^^^ w := Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)
      rw [if_neg h', if_neg h]; exact eq
theorem z61 (mask w : Word) : ze7 mask w = w ∨ ze7 mask w = mask ^^^ w := by
  unfold ze7; split <;> simp
theorem z7f (mask w : Word) : ze7 mask (ze7 mask w) = ze7 mask w := by
  rcases z61 mask w with h | h
  · rw [h, h]
  · rw [h, z81, h]
theorem z82 (mask : Word) : ze7 mask 0 = 0 := by
  unfold ze7
  rw [Nat.xor_zero]
  by_cases h : 0 < mask
  · rw [if_pos h]
  · have hm : mask = 0 := Nat.eq_zero_of_not_pos h
    rw [hm]; rfl
theorem z80 (mask : Word) : ze7 mask mask = 0 := by
  have h : ze7 mask (mask ^^^ 0) = ze7 mask 0 := z81 mask 0
  rwa [Nat.xor_zero, z82] at h
theorem zc1 {mask w : Word} (hw : zf5 mask w) : zf5 mask (mask ^^^ w) := by
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun n : Nat => n.testBit i) hw
  simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
  cases hm : mask.testBit i <;> simp_all
theorem zb1 {mask w : Word} (hw : zf5 mask w) : zf5 mask (ze7 mask w) := by
  rcases z61 mask w with h | h
  · rw [h]; exact hw
  · rw [h]; exact zc1 hw
theorem zc4 {mask w : Word} (hp : zc3 mask w) : zc3 mask (mask ^^^ w) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [z50, Nat.xor_zero] at this
    exact hp.2 this
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [z50, Nat.xor_self] at this
    exact hp.1 this
theorem zb3 {mask w : Word} (hp : zc3 mask w) : zc3 mask (ze7 mask w) := by
  rcases z61 mask w with h | h
  · rw [h]; exact hp
  · rw [h]; exact zc4 hp
theorem z91 {mask a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
theorem za8 {mask a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) :
    mask ^^^ (a ||| b) = (mask ^^^ a) &&& (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
theorem z1a {mask a : Word} (ma : zf5 mask a) : a &&& (mask ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem z26 {mask a : Word} (ma : zf5 mask a) : a ||| (mask ^^^ a) = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem z5f {mask a : Word} (ma : zf5 mask a) : a ||| mask = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all
def AvBin (mask : Word) (bank : List Word) (w : Word) : Prop :=
  w = 0 ∨ w = mask ∨ w ∈ bank ∨ (mask ^^^ w) ∈ bank
theorem zce {mask : Word} {bank : List Word} {w : Word}
    (h : AvBin mask bank w) : AvBin mask bank (mask ^^^ w) := by
  rcases h with rfl | hmask | hm | hm
  · exact Or.inr (Or.inl (Nat.xor_zero mask))
  · rw [hmask]; exact Or.inl (Nat.xor_self mask)
  · exact Or.inr (Or.inr (Or.inr (by rwa [z50])))
  · exact Or.inr (Or.inr (Or.inl hm))
theorem z89 {mask : Word} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (av : AvBin mask small w) : AvBin mask big w := by
  rcases av with rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
  · simpa [z50] using zce (sub (mask ^^^ w) h)
theorem za1 {mask : Word} {bank : List Word} {w : Word}
    (h : z68 mask bank w) : AvBin mask bank w := by
  rcases h with rfl | rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hm))
theorem z97 {mask : Word} {bank : List Word} {w : Word}
    (all : ∀ x ∈ bank, zf5 mask x) (av : AvBin mask bank w) : zf5 mask w := by
  rcases av with rfl | rfl | hm | hm
  · simp [zf5]
  · simp [zf5]
  · exact all _ hm
  · simpa [z50] using zc1 (all _ hm)
def ze9 (mask : Word) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvBin mask bank a ∧ AvBin mask bank b ∧ (out = a &&& b ∨ out = a ||| b)
theorem z5b {mask : Word} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (g : ze9 mask small out) : ze9 mask big out := by
  rcases g with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, z89 sub ha, z89 sub hb, eq⟩
theorem z5e {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ x ∈ bank, zf5 mask x) (g : ze9 mask bank out) : zf5 mask out := by
  rcases g with ⟨a, b, ha, hb, rfl | rfl⟩
  · have ma := z97 all ha; have mb := z97 all hb
    simp only [zf5] at ma mb ⊢; rw [Nat.land_assoc, mb]
  · have ma := z97 all ha; have mb := z97 all hb
    apply Nat.eq_of_testBit_eq; intro i
    have ba := congrArg (fun n : Nat => n.testBit i) ma
    have bb := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at ba bb ⊢
    cases hm : mask.testBit i <;> simp_all
def z69 (mask : Word) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => ze9 mask roots w ∧ z69 mask (w :: roots) ws
def BinLower (mask : Word) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, z69 mask roots values →
    AvBin mask (values ++ roots) target → minimum ≤ values.length
theorem z36 {mask : Word} {small big values : List Word}
    (supply : ∀ w ∈ small, AvBin mask big w) (build : z69 mask small values) :
    z69 mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨z5b supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
    · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)
theorem z35 {mask : Word} {roots first second : List Word}
    (left : z69 mask roots first)
    (right : z69 mask (first ++ roots) second) :
    z69 mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    exact z36 (fun x hx => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) right
def zf6 (mask : Word) (op : Nat) (a b : Word) : Word :=
  if op == 0 then a &&& b
  else if op == 1 then a ||| b
  else if op == 2 then a &&& (mask ^^^ b)
  else (mask ^^^ a) &&& b
def zc2 (mask : Word) (op : Nat) (a b : Word) : Word :=
  ze7 mask (zf6 mask op a b)
def zf3 (op : Nat) : Nat :=
  if op == 2 then 3 else if op == 3 then 2 else op
theorem zc9 {op : Nat} (h : op < 4) : zf3 op < 4 := by
  unfold zf3
  split
  · decide
  · split
    · decide
    · exact h
theorem za2 (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    zf6 mask (zf3 op) b a = zf6 mask op a b := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [zf6, zf3, Nat.land_comm, Nat.lor_comm]
theorem z48 (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    zc2 mask (zf3 op) b a = zc2 mask op a b := by
  unfold zc2; rw [za2 mask hop]
theorem z23 {mask : Word} {bank : List Word} {op : Nat} {a b : Word}
    (hop : op < 4) (ma : zf5 mask a) (mb : zf5 mask b)
    (ha : AvBin mask bank a) (hb : AvBin mask bank b) :
    ze9 mask bank (zc2 mask op a b) := by
  have hna := zce ha
  have hnb := zce hb
  have mna := zc1 ma
  have mnb := zc1 mb
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  unfold zc2
  rcases z61 mask (zf6 mask op a b) with heq | heq
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨a, b, ha, hb, Or.inl rfl⟩
    · exact ⟨a, b, ha, hb, Or.inr rfl⟩
    · exact ⟨a, mask ^^^ b, ha, hnb, Or.inl rfl⟩
    · exact ⟨mask ^^^ a, b, hna, hb, Or.inl rfl⟩
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inr (z91 ma mb)⟩
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inl (za8 ma mb)⟩
    · refine ⟨mask ^^^ a, b, hna, hb, Or.inr ?_⟩
      change mask ^^^ (a &&& (mask ^^^ b)) = (mask ^^^ a) ||| b
      rw [z91 ma mnb, z50]
    · refine ⟨a, mask ^^^ b, ha, hnb, Or.inr ?_⟩
      change mask ^^^ ((mask ^^^ a) &&& b) = a ||| (mask ^^^ b)
      rw [z91 mna mb, z50]
def LiveBin (mask target : Word) : Nat → Finset Word → Prop
  | 0, S => S = {ze7 mask target} ∧ zc3 mask target
  | k + 1, S =>
    ∃ (U : Finset Word) (a b : Word) (op : Nat),
      op < 4 ∧ S = insert a (insert b U) ∧
      zc3 mask a ∧ zc3 mask b ∧ a ≠ b ∧
      ze7 mask a = a ∧ ze7 mask b = b ∧
      zc2 mask op a b ∉ insert a (insert b U) ∧
      LiveBin mask target k (insert (zc2 mask op a b) U)
theorem LiveBin.stop {mask target : Word} (hp : zc3 mask target) :
    LiveBin mask target 0 {ze7 mask target} := ⟨rfl, hp⟩
theorem LiveBin.step {mask target : Word} {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
    (hop : op < 4) (ha : zc3 mask a) (hb : zc3 mask b) (hab : a ≠ b)
    (na : ze7 mask a = a) (nb : ze7 mask b = b)
    (hfresh : zc2 mask op a b ∉ insert a (insert b U))
    (tail : LiveBin mask target k (insert (zc2 mask op a b) U)) :
    LiveBin mask target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hfresh, tail⟩
theorem LiveBin.ind {mask target : Word}
    {motive : ∀ (k : Nat) (S : Finset Word), LiveBin mask target k S → Prop}
    (stop : ∀ (hp : zc3 mask target), motive 0 {ze7 mask target} (LiveBin.stop hp))
    (step : ∀ {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
      (hop : op < 4) (ha : zc3 mask a) (hb : zc3 mask b) (hab : a ≠ b)
      (na : ze7 mask a = a) (nb : ze7 mask b = b)
      (hfresh : zc2 mask op a b ∉ insert a (insert b U))
      (tail : LiveBin mask target k (insert (zc2 mask op a b) U)),
      motive k (insert (zc2 mask op a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (LiveBin.step hop ha hb hab na nb hfresh tail))
    {k : Nat} {S : Finset Word} (h : LiveBin mask target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hf, tail⟩ := h
    exact step hop ha hb hab na nb hf tail (ih tail)
theorem z95 {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : ∀ a ∈ S, zc3 mask a ∧ ze7 mask a = a := by
  induction h using LiveBin.ind with
  | stop hp =>
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨zb3 hp, z7f mask target⟩
  | step hop ha hb hab na nb hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨ha, na⟩, ⟨hb, nb⟩, fun w hw => ih w (Finset.mem_insert_of_mem hw)⟩
theorem zae {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : S.card ≤ k + 1 := by
  induction h using LiveBin.ind with
  | stop => simp
  | @step k U a b op hop ha hb hab na nb hf tail ih =>
    have hu : zc2 mask op a b ∉ U := fun hm =>
      hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
def zb7 (mask : Word) (nws : List Word) (w : Word) : Prop :=
  ∃ op a b, op < 4 ∧ a ∈ nws ∧ b ∈ nws ∧ zc3 mask a ∧ zc3 mask b ∧
    ze7 mask a = a ∧ ze7 mask b = b ∧ a ≠ b ∧ w = zc2 mask op a b
theorem z3b {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, zf5 mask w) (g : ze9 mask bank out) :
    zf4 mask (bank.map (ze7 mask)) (ze7 mask out) ∨
    zb7 mask (bank.map (ze7 mask)) (ze7 mask out) := by
  let nbank := bank.map (ze7 mask)
  have c0 : zf4 mask nbank 0 := Or.inr fun h => h.1 rfl
  have cnorm (x : Word) (hx : AvBin mask bank x) :
      x = 0 ∨ x = mask ∨ (ze7 mask x ∈ nbank ∧ zc3 mask (ze7 mask x)) := by
    by_cases hz : x = 0
    · exact Or.inl hz
    by_cases hm : x = mask
    · exact Or.inr (Or.inl hm)
    have hp : zc3 mask x := ⟨hz, hm⟩
    refine Or.inr (Or.inr ⟨?_, zb3 hp⟩)
    rcases (hx.resolve_left hz).resolve_left hm with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← z81]; exact List.mem_map_of_mem hmem
  rcases g with ⟨a, b, ha, hb, eq⟩
  have ma := z97 all ha
  have mb := z97 all hb
  have trivial_word (w : Word) (hw : AvBin mask bank w) : zf4 mask nbank (ze7 mask w) := by
    rcases cnorm w hw with rfl | rfl | ⟨hm, _⟩
    · rw [z82]; exact c0
    · rw [z80]; exact c0
    · exact Or.inl hm
  rcases cnorm a ha with rfl | rfl | ⟨hma, pa⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.zero_and, z82]; exact Or.inl c0
    · simp only [Nat.zero_or]; exact Or.inl (trivial_word b hb)
  · rcases eq with rfl | rfl
    · rw [Nat.land_comm, mb]; exact Or.inl (trivial_word b hb)
    · rw [Nat.lor_comm, z5f mb, z80]; exact Or.inl c0
  rcases cnorm b hb with rfl | rfl | ⟨hmb, pb⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.and_zero, z82]; exact Or.inl c0
    · simp only [Nat.or_zero]; exact Or.inl (trivial_word a ha)
  · rcases eq with rfl | rfl
    · rw [ma]; exact Or.inl (trivial_word a ha)
    · rw [z5f ma, z80]; exact Or.inl c0
  let na := ze7 mask a
  let nb := ze7 mask b
  have mna : zf5 mask na := zb1 ma
  have mnb : zf5 mask nb := zb1 mb
  by_cases same : na = nb
  · have hrel : b = a ∨ b = mask ^^^ a := by
      rcases z61 mask a with ea | ea <;> rcases z61 mask b with eb | eb
      · left; exact eb.symm.trans (same.symm.trans ea)
      · right
        have h1 : a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [z50] at this; exact this.symm
      · right; exact eb.symm.trans (same.symm.trans ea)
      · left
        have h1 : mask ^^^ a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [z50, z50] at this; exact this.symm
    rcases hrel with rfl | rfl <;> rcases eq with rfl | rfl
    · rw [Nat.and_self]; exact Or.inl (Or.inl hma)
    · rw [Nat.or_self]; exact Or.inl (Or.inl hma)
    · rw [z1a ma, z82]; exact Or.inl c0
    · rw [z26 ma, z80]; exact Or.inl c0
  have ea : a = na ∨ a = mask ^^^ na := by
    rcases z61 mask a with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
  have eb : b = nb ∨ b = mask ^^^ nb := by
    rcases z61 mask b with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
  have mkWit (op : Nat) (hop : op < 4) (heq : ze7 mask out = zc2 mask op na nb) :
      zb7 mask nbank (ze7 mask out) :=
    ⟨op, na, nb, hop, hma, hmb, pa, pb, z7f mask a, z7f mask b, same, heq⟩
  right
  rcases eq with hout | hout <;> rcases ea with hea | hea <;> rcases eb with heb | heb
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 2 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb, ← za8 mna mnb, z81]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by
      have h1 : mask ^^^ ((mask ^^^ na) &&& nb) = na ||| (mask ^^^ nb) := by
        rw [z91 (zc1 mna) mnb, z50]
      rw [hout, hea, heb, ← h1, z81]; rfl)
  · exact mkWit 2 (by decide) (by
      have h1 : mask ^^^ (na &&& (mask ^^^ nb)) = (mask ^^^ na) ||| nb := by
        rw [z91 mna (zc1 mnb), z50]
      rw [hout, hea, heb, ← h1, z81]; rfl)
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb, ← z91 mna mnb, z81]; rfl)
theorem zf1 {mask target : Word} {nws : List Word} {z : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S)
    (hz : zf4 mask nws z ∨ zb7 mask nws z) (sub : ∀ a ∈ S, a ∈ nws ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveBin mask target k' S' ∧ ∀ a ∈ S', a ∈ nws := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ nws
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ nws ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := (z95 h z hm).1
      rcases hz with hr | ⟨op, a, b, hop, ha, hb, pa, pb, na, nb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (zc2 mask op a b)
        have ht : LiveBin mask target k (insert (zc2 mask op a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ nws := by
          intro v hv
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hmem
        have hf : zc2 mask op a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k + 1, insert a (insert b U), Nat.le_refl _,
          LiveBin.step hop pa pb hab na nb hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem z59 {mask target : Word} {roots values : List Word}
    (all : ∀ w ∈ roots, zf5 mask w) (builds : z69 mask roots values)
    (hit : AvBin mask (values ++ roots) target) (p : zc3 mask target) :
    ∃ k S, k ≤ values.length ∧ LiveBin mask target k S ∧ ∀ w ∈ S, w ∈ roots.map (ze7 mask) := by
  have hm : ze7 mask target ∈ (values ++ roots).map (ze7 mask) := by
    rcases (hit.resolve_left p.1).resolve_left p.2 with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← z81]; exact List.mem_map_of_mem hmem
  induction values generalizing roots with
  | nil =>
    exact ⟨0, {ze7 mask target}, Nat.zero_le _, LiveBin.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, zf5 mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact z5e all builds.1
      · exact all _ hv
    have ht : AvBin mask (ws ++ w :: roots) target := by
      rcases hit with rfl | rfl | hmem | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
    have hm' : ze7 mask target ∈ (ws ++ w :: roots).map (ze7 mask) := by
      rcases (ht.resolve_left p.1).resolve_left p.2 with hmem | hmem
      · exact List.mem_map_of_mem hmem
      · rw [← z81]; exact List.mem_map_of_mem hmem
    obtain ⟨k, S, hk, live, sub⟩ := ih next builds.2 ht hm'
    have available : ∀ v ∈ S, v ∈ roots.map (ze7 mask) ++ [ze7 mask w] := by
      intro v h
      simpa [List.map_cons, or_comm] using sub v h
    obtain ⟨k', S', hk', hl, hsub⟩ := zf1 live (z3b all builds.1) available
    exact ⟨k', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem zb6 {i j mask w : Word} (m : ze1 i j mask) (hw : ze1 i j w) :
    ze1 i j (ze7 mask w) := by
  rcases z61 mask w with h | h
  · rw [h]; exact hw
  · rw [h]; simp only [ze1, Nat.testBit_xor] at m hw ⊢; rw [m, hw]
theorem z7c {mask target : Word} {i j k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) (m : ze1 i j mask)
    (all : ∀ w ∈ S, ze1 i j w) : ze1 i j target := by
  induction h using LiveBin.ind with
  | stop =>
    have hn := all _ (Finset.mem_singleton_self _)
    rcases z61 mask target with h | h
    · rwa [h] at hn
    · rw [h] at hn
      change mask.testBit i = mask.testBit j at m
      change (mask ^^^ target).testBit i = (mask ^^^ target).testBit j at hn
      rw [Nat.testBit_xor, Nat.testBit_xor, m] at hn
      change target.testBit i = target.testBit j
      cases hmj : mask.testBit j <;> cases hti : target.testBit i <;> cases htj : target.testBit j <;> simp_all
  | @step k U a b op hop pa pb hab na nb hf tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · unfold zc2
      apply zb6 m
      have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have mm : mask.testBit i = mask.testBit j := m
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;>
        simp [zf6, ze1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, aa, bb, mm]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem z18 {mask goal : Word} {ws : List Word} {k : Nat}
    (goalMask : zf5 mask goal) (live : LiveBin mask goal k ws.toFinset) :
    z90 false ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : z90 false ws goal (mask ^^^ goal) = false := by
    cases h : z90 false ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := z2e openPair
  have pm := z62 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => z62 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  have same := z7c live (pm.trans nm.1.symm) (fun w hw => by
    simpa [ze1] using agree w (List.mem_toFinset.mp hw))
  simp [ze1, hp, nm.2] at same
theorem z11 {mask target : Word} {stock : List Word} {entry : Witness}
    {S : Finset Word} {k : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (ze7 mask)) (live : LiveBin mask target k S) :
    ze7 mask (zb5 entry) ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, ze1 p n x := by
    intro x hx
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
    have horig : orig ≠ w := fun e => no (by simpa [zb5, e] using hx)
    have h := List.all_eq_true.mp rest orig omem
    have hag : ze1 p n orig := by simpa [horig, ze1] using h
    exact zb6 (mp.trans mn.symm) hag
  have agree := z7c live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [ze1, tp, falseBit] at agree
def z8c (m g : Word) : Nat → Finset Word → Prop
  | 0, s => g ∈ s ∨ (m ^^^ g) ∈ s
  | n + 1, s => z8c m g n s ∨
      ∃ a b, (a ∈ s ∨ m ^^^ a ∈ s) ∧ (b ∈ s ∨ m ^^^ b ∈ s) ∧
        ∃ d : Bool, z8c m g n (insert (zea d a b) s)
theorem z86 {m g : Word} {n : Nat} {s q : Finset Word}
    (sub : ∀ w ∈ s, w ∈ q ∨ m ^^^ w ∈ q) (h : z8c m g n s) : z8c m g n q := by
  induction n generalizing s q with
  | zero =>
    rcases h with h1 | h1
    · exact sub g h1
    · rcases sub (m ^^^ g) h1 with h2 | h2
      · exact Or.inr h2
      · rw [z50] at h2; exact Or.inl h2
  | succ n ih =>
    have subPair {x : Word} (hx : x ∈ s ∨ m ^^^ x ∈ s) : x ∈ q ∨ m ^^^ x ∈ q := by
      rcases hx with h1 | h1
      · exact sub x h1
      · rcases sub (m ^^^ x) h1 with h2 | h2
        · exact Or.inr h2
        · rw [z50] at h2; exact Or.inl h2
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · exact Or.inl (ih sub h)
    · refine Or.inr ⟨a, b, subPair ha, subPair hb, d, ih ?_ h⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases sub w hw with hq | hq
        · exact Or.inl (Finset.mem_insert_of_mem hq)
        · exact Or.inr (Finset.mem_insert_of_mem hq)
theorem z29 {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : z8c mask goal n pool) (supply : ∀ w ∈ pool, AvBin mask bank w) :
    ∃ values, values.length ≤ n ∧ z69 mask bank values ∧
      AvBin mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero =>
    refine ⟨[], Nat.le_refl _, trivial, ?_⟩
    rcases h with h1 | h1
    · exact supply goal h1
    · simpa [z50] using zce (supply _ h1)
  | succ n ih =>
    have supPair {w : Word} (hw : w ∈ pool ∨ mask ^^^ w ∈ pool) : AvBin mask bank w := by
      rcases hw with h1 | h1
      · exact supply w h1
      · simpa [z50] using zce (supply _ h1)
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · let w := zea d a b
      have g : ze9 mask bank w :=
        ⟨a, b, supPair ha, supPair hb, by cases d <;> simp [w, zea]⟩
      have growing : ∀ v ∈ insert w pool, AvBin mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact z89 (fun _ hh => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hh)))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih h growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)))) hit
theorem zd0 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) (a b : Word) :
    zf6 mask op a b &&& m = zf6 m op (a &&& m) (b &&& m) := by
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact zd1 m a b false
  · exact zd1 m a b true
  · change (a &&& (mask ^^^ b)) &&& m = (a &&& m) &&& (m ^^^ (b &&& m))
    rw [← zf7 sub b]; exact zd1 m a (mask ^^^ b) false
  · change ((mask ^^^ a) &&& b) &&& m = (m ^^^ (a &&& m)) &&& (b &&& m)
    rw [← zf7 sub a]; exact zd1 m (mask ^^^ a) b false
theorem zf8 {mask m : Word} (sub : mask &&& m = m) (a : Word) :
    zc0 m (ze7 mask a) ↔ zc0 m a := by
  rcases z61 mask a with h | h
  · rw [h]
  · rw [h]; exact zfc sub a
theorem zd5 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (ha : zc0 m a) (hb : zc0 m b) : zc0 m (zc2 mask op a b) := by
  rw [zc2, zf8 sub]
  unfold zc0 at *
  rw [zd0 sub hop]
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [zf6, ha, hb]
theorem z9d {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (h : zc0 m a ∨ zc0 m b) :
    zf6 mask op a b &&& m = 0 ∨ zf6 mask op a b &&& m = m ∨
    zf6 mask op a b &&& m = a &&& m ∨ zf6 mask op a b &&& m = m ^^^ (a &&& m) ∨
    zf6 mask op a b &&& m = b &&& m ∨ zf6 mask op a b &&& m = m ^^^ (b &&& m) := by
  rw [zd0 sub hop]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]; simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by rw [Nat.lor_comm]; exact z5f (z9b m x)
  have top3 (x : Word) : (m ^^^ (x &&& m)) &&& m = m ^^^ (x &&& m) :=
    zc1 (z9b m x)
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := z9b m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  have right3 (x : Word) : m &&& (m ^^^ (x &&& m)) = m ^^^ (x &&& m) := by
    rw [Nat.land_comm]; exact top3 x
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> rcases h with (ha | ha) | (hb | hb) <;>
    simp [zf6, *, top1, top2, top3, right1, right2, right3]
theorem z5c {mask goal : Word} {k : Nat} {s : Finset Word}
    (run : LiveBin mask goal k s) (m : Word) (submask : mask &&& m = m)
    (properGoal : ¬ zc0 m goal) :
    ∃ n, n + (zeb m s).card ≤ k ∧ z8c m (goal &&& m) n (z63 m s) := by
  induction run using LiveBin.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · have pgn : ¬ zc0 m (ze7 mask goal) := by rwa [zf8 submask]
      simp only [zeb, Finset.filter_singleton, pgn, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · rcases z61 mask goal with h | h
      · left; simp [z63, z9e, h]
      · right; rw [← zf7 submask goal, ← h]; simp [z63, z9e]
  | @step k u a b op hop pa pb ab na nb fresh tail ih =>
    let v := zc2 mask op a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (zeb m (insert v u)).card ≤ k at cap
    rw [zfb nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    have hv_rel : v &&& m = zf6 mask op a b &&& m ∨
        v &&& m = m ^^^ (zf6 mask op a b &&& m) := by
      rcases z61 mask (zf6 mask op a b) with h | h
      · left; simp [v, zc2, h]
      · right; simp [v, zc2, h, zf7 submask]
    by_cases simple : zc0 m a ∨ zc0 m b
    · have budget : n + (zeb m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : zc0 m a <;> by_cases fb : zc0 m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : zc0 m v := zd5 submask hop fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, z86 ?_ built⟩
      intro w hw
      simp only [z63, zfd, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · have sc := z9d submask hop simple
        rcases hv_rel with e | e <;> rw [e]
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inr (Or.inl (Nat.xor_zero m)))
          · exact Or.inl (Or.inl (Nat.xor_self m))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (by rw [z50]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [z50]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (by rw [z50]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · have fa : ¬zc0 m a := fun h => simple (Or.inl h)
      have fb : ¬zc0 m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha_in : a &&& m ∈ z63 m (insert a (insert b u)) := by simp [z63, zfd]
      have hb_in : b &&& m ∈ z63 m (insert a (insert b u)) := by simp [z63, zfd]
      have hna_in : m ^^^ (m ^^^ (a &&& m)) ∈ z63 m (insert a (insert b u)) := by
        rwa [z50]
      have hnb_in : m ^^^ (m ^^^ (b &&& m)) ∈ z63 m (insert a (insert b u)) := by
        rwa [z50]
      have mkStep {a' b' : Word} {d : Bool}
          (ha' : a' ∈ z63 m (insert a (insert b u)) ∨ m ^^^ a' ∈ z63 m (insert a (insert b u)))
          (hb' : b' ∈ z63 m (insert a (insert b u)) ∨ m ^^^ b' ∈ z63 m (insert a (insert b u)))
          (heq : zf6 mask op a b &&& m = zea d a' b') :
          ∃ n', n' + (zeb m (insert a (insert b u))).card ≤ k + 1 ∧
            z8c m (goal &&& m) n' (z63 m (insert a (insert b u))) := by
        refine ⟨n + 1, by omega, Or.inr ⟨a', b', ha', hb', d, z86 ?_ built⟩⟩
        intro w hw
        simp only [z63, zfd, Finset.mem_insert] at hw ⊢
        rcases hw with rfl | rfl | rfl | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases hv_rel with e | e
          · exact Or.inl (Or.inl (e.trans heq))
          · exact Or.inr (by rw [e, z50]; exact Or.inl heq)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inl hb_in) (zd0 (op := 0) submask (by decide) a b)
      · exact mkStep (d := true) (Or.inl ha_in) (Or.inl hb_in) (zd0 (op := 1) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inr hnb_in) (zd0 (op := 2) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inr hna_in) (Or.inl hb_in) (zd0 (op := 3) submask (by decide) a b)
def z99 (mask w : Word) : Word :=
  dagForceWord (mask ^^^ w) (fun c => if Nat.blt w c then w else c)
theorem z49 (mask w : Word) : z99 mask w = ze7 mask w := by
  simp [z99, ze7, z55, Nat.blt_eq]
def z60 (mask op x y : Word) : Word :=
  z99 mask (zf6 mask op x y)
theorem z2f (mask op x y : Word) : z60 mask op x y = zc2 mask op x y :=
  z49 mask (zf6 mask op x y)
def z51 (bank : List Word) (v : Word) : Bool :=
  v == 0 || bank.contains v
theorem z13 {mask : Word} {orig bank : List Word} {w : Word}
    (mw : zf5 mask w) (hbank : ∀ x ∈ bank, AvBin mask orig x)
    (h : z51 bank (ze7 mask w) = true) : AvBin mask orig w := by
  simp only [z51, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with hz | hm
  · rcases z61 mask w with e | e
    · exact Or.inl (e.symm.trans hz)
    · have : mask ^^^ w = 0 := e.symm.trans hz
      have h1 : w = mask := by
        have h2 := congrArg (fun z => mask ^^^ z) this
        rw [z50, Nat.xor_zero] at h2
        exact h2
      exact Or.inr (Or.inl h1)
  · have hav := hbank _ hm
    rcases z61 mask w with e | e
    · rwa [e] at hav
    · rw [e] at hav
      have := zce hav
      rwa [z50] at this
def z85 (mask : Word) (nstock needed : List Word) (word : Word) : List Word :=
  dagForceWord (z99 mask (word &&& mask)) (fun v =>
    if z51 nstock v || needed.contains v then needed else v :: needed)
def z4b (mask : Word) (nstock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (z85 mask nstock seen word)) words) []
def z30 (mask : Word) (nstock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (dagForceWord (z99 mask (out &&& mask)) (fun vo =>
        if seen.contains vo then
          z85 mask nstock (z85 mask nstock seen a) b else seen)))
    history start
def z31 (mask : Word) (nbank : List Word) (v ma mb : Word) : Bool :=
  z51 nbank (z99 mask ma) && z51 nbank (z99 mask mb) &&
    (v == z99 mask (ma &&& mb) || v == z99 mask (ma ||| mb) ||
     v == z99 mask (ma &&& (mask ^^^ mb)) || v == z99 mask ((mask ^^^ ma) &&& mb))
theorem zd {mask : Word} {orig nbank : List Word} {v ma mb : Word}
    (hma : zf5 mask ma) (hmb : zf5 mask mb)
    (hbank : ∀ x ∈ nbank, AvBin mask orig x)
    (h : z31 mask nbank v ma mb = true) : ze9 mask orig v := by
  simp only [z31, z49, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  have havA := z13 hma hbank ha
  have havB := z13 hmb hbank hb
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact z23 (op := 0) (by decide) hma hmb havA havB
  · exact z23 (op := 1) (by decide) hma hmb havA havB
  · exact z23 (op := 2) (by decide) hma hmb havA havB
  · exact z23 (op := 3) (by decide) hma hmb havA havB
def z32 (mask : Word) (needed : List Word) : List (Word × Word × Word) → List Word → List Word
  | [], _ => []
  | (w, a, b) :: rs, nbank =>
      dagForceWord (z99 mask (w &&& mask)) (fun v =>
        if needed.contains v && !z51 nbank v then
          dagForceWord (a &&& mask) (fun ma =>
            dagForceWord (b &&& mask) (fun mb =>
              if z31 mask nbank v ma mb then
                v :: z32 mask needed rs (v :: nbank)
              else z32 mask needed rs nbank))
        else z32 mask needed rs nbank)
theorem z8 (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (orig nbank : List Word) (hbank : ∀ x ∈ nbank, AvBin mask orig x) :
    z69 mask orig (z32 mask needed recipes nbank) ∧
      ∀ x ∈ z32 mask needed recipes nbank, x ∈ z32 mask needed recipes nbank := by
  refine ⟨?_, fun _ h => h⟩
  induction recipes generalizing orig nbank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change z69 mask orig (dagForceWord (z99 mask (w &&& mask)) (fun v =>
      if needed.contains v && !z51 nbank v then
        dagForceWord (a &&& mask) (fun ma =>
          dagForceWord (b &&& mask) (fun mb =>
            if z31 mask nbank v ma mb then
              v :: z32 mask needed recipes (v :: nbank)
            else z32 mask needed recipes nbank))
      else z32 mask needed recipes nbank))
    simp only [z55, z49]
    split
    · split
      · rename_i h1 h2
        refine ⟨zd (z9b mask a) (z9b mask b) hbank h2, ?_⟩
        apply ih (ze7 mask (w &&& mask) :: orig) (ze7 mask (w &&& mask) :: nbank)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact z89 (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hy)))) (hbank x hx)
      · exact ih orig nbank hbank
    · exact ih orig nbank hbank
def za (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, _) := bound
  let (fuel, ws, history) := state
  dagForceWord (fuel - zbb mask ws) (fun remaining =>
    if Nat.blt remaining lower then
      z70 (z4b mask nstock ws) (fun start =>
        if Nat.blt (start.length + remaining) lower then
          z70 (z30 mask nstock history start) (fun needed =>
            if Nat.blt (needed.length + remaining) lower then
              z70 (z32 mask needed history.reverse nstock) (fun replay =>
                Nat.blt (replay.length + remaining) lower &&
                  ws.all (fun w => dagForceWord (z99 mask (w &&& mask)) (fun v =>
                    z51 (replay ++ nstock) v)))
            else false)
        else false)
    else false)
def zb (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => za state bound || later) bounds
def z6 (target : Word) (bounds : List Bound) (cont : List Bound → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Bound → Bool) → Bool) (fun k => k [])
    (fun b _ next k =>
      dagForceWord b.1 (fun m' =>
        dagForceWord b.2.2.2 (fun g' =>
          if (target &&& m') == g' && g' != 0 && g' != m' then
            z70 (b.2.1.map (fun w => z99 m' w)) (fun nst' =>
              next (fun rest => k ((m', nst', b.2.2.1, g') :: rest)))
          else next k))) bounds) cont
theorem z2 (target : Word) (bounds : List Bound) (cont : List Bound → Bool) :
    z6 target bounds cont =
      cont ((bounds.filter (z37 target)).map (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) := by
  induction bounds generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨m, st, lo, g⟩ := b
    change dagForceWord m (fun m' => dagForceWord g (fun g' =>
      if (target &&& m') == g' && g' != 0 && g' != m' then
        z70 (st.map (fun w => z99 m' w)) (fun nst' =>
          z6 target bs (fun rest => cont ((m', nst', lo, g') :: rest)))
      else z6 target bs cont)) = _
    simp only [z55, z3e, List.filter_cons, z37]
    have hm : st.map (fun w => z99 m w) = st.map (ze7 m) := by
      congr 1; funext w; exact z49 m w
    by_cases hc : ((target &&& m) == g && g != 0 && g != m) = true
    · simp only [hc, ite_true, hm, List.map_cons]; exact ih _
    · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ite_false]; exact ih _
def ze (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, nstock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - zbb mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        z70 (z4b mask nstock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            z70 (z30 mask nstock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                z70 (z32 mask needed history.reverse nstock) (fun replay =>
                  Nat.blt (replay.length + remaining) lower &&
                    ws.all (fun w => dagForceWord (z99 mask (w &&& mask)) (fun v =>
                      z51 (replay ++ nstock) v)))
              else false)
          else false)
      else false)
def z6a (mask : Word) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w || bank.contains (mask ^^^ w)
theorem z1c {mask : Word} {bank : List Word} {v : Word} :
    z6a mask bank v = true ↔ AvBin mask bank v := by
  simp [z6a, AvBin, or_assoc]
def KnownBin (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem extendKnownBin {bound : Bound} {bounds : List Bound}
    (old : KnownBin bounds)
    (new : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    KnownBin (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def zcb (mask target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveBin mask target k state.2.1.toFinset
theorem z4 {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : zcb mask target state) :
    ze target state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let nstock := stock.map (ze7 cut)
  let needed := z30 cut nstock history (z4b cut nstock ws)
  let replay := z32 cut needed history.reverse nstock
  simp only [ze, z55, z3e, z78, z49,
    Nat.blt_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  have hlen : replay.length + (fuel - zd6 cut ws) < minimum := Nat.blt_eq.mp length
  have pn : ¬zc0 cut target := by simpa [zc0, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := z5c live cut submask pn
  rw [← z77 cut nd] at hn
  change n + zd6 cut ws ≤ k at hn
  have hnst : ∀ x ∈ nstock, AvBin cut stock x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rcases z61 cut s with e | e
    · rw [e]; exact Or.inr (Or.inr (Or.inl hs))
    · rw [e]; exact Or.inr (Or.inr (Or.inr (by rwa [z50])))
  have hrep := (z8 cut needed history.reverse stock nstock hnst).1
  have hbank : ∀ x ∈ replay ++ nstock, AvBin cut (replay ++ stock) x := by
    intro x hx
    rcases List.mem_append.mp hx with hr | hs
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left stock hr)))
    · exact z89 (fun y hy => Or.inr (Or.inr (Or.inl (List.mem_append_right replay hy)))) (hnst x hs)
  have supply : ∀ w ∈ z63 cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [z63, z9e, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact z13 (z9b cut v) hbank (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := z29 build supply
  have both := z35 hrep built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact z89 (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem z3 {mask target : Word} {bounds : List Bound} {state : RowState}
    (known : KnownBin bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hdr : ∀ b ∈ bounds, z37 target b = true)
    (viable : zcb mask target state) :
    zb (bounds.map (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (za state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) ||
      zb (bounds.map (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) state) = false
    have h1 := z4 (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable
    have hh := hdr bound List.mem_cons_self
    have heq : za state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) =
        ze target state (bound.1, bound.2.1.map (ze7 bound.1), bound.2.2.1, bound.2.2.2) := by
      obtain ⟨f, ws, hist⟩ := state
      obtain ⟨m, st, lo, g⟩ := bound
      simp only [z37] at hh
      simp only [za, ze, hh, Bool.true_and]
    rw [heq, h1]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
      (fun b hb => hdr b (List.mem_cons_of_mem _ hb))
theorem z8d {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    {values : List Word} (h : z69 m roots values) :
    z69 n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvBin n bank (f v))
      (h : AvBin m roots v) : AvBin n bank (f v) := by
    rcases h with rfl | rfl | hv | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
    · have h1 := src _ hv; rw [invert] at h1; simpa [z50] using zce h1
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)
theorem zaf {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    (bound : BinLower n bank (f goal) minimum) :
    BinLower m roots goal minimum := by
  intro values build hit
  suffices AvBin n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (z8d f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ (List.mem_map_of_mem hv))))
    · exact z89 (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw)))) (supply _ hr)
  · rcases List.mem_append.mp mem with hv | hr
    · have h1 : f (m ^^^ goal) ∈ values.map f ++ bank := List.mem_append_left _ (List.mem_map_of_mem hv)
      rw [invert] at h1
      exact Or.inr (Or.inr (Or.inr h1))
    · have h1 := supply _ hr
      rw [invert] at h1
      exact z89 (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw))))
        (by simpa [z50] using zce h1)
theorem z28 {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => z6a oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvBin oldMask old (rename w) := by
  intro w hw
  exact z1c.mp (List.all_eq_true.mp h w hw)
def dagShiftCheckBin (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && z57 mask move width 0 &&
    Nat.beq (ze2 mask move mask) oldMask && Nat.beq (ze2 mask move goal) oldGoal &&
    stock.all (fun w => z6a oldMask old (ze2 mask move w))
theorem dagShiftLowerBin {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : BinLower oldMask old oldGoal min)
    (ok : dagShiftCheckBin width mask goal oldMask oldGoal stock old move = true) :
    BinLower mask stock goal min := by
  simp only [dagShiftCheckBin, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := z75 bounded unique
  have zero : ze2 mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr; rw [z56]; simp
  apply zaf (ze2 mask move) zero masks (fun w => by rw [xorG, masks]) andG orG (z28 supply)
  rwa [goals]
def z94 (a b op keep : Nat) : Nat := ((a * 64 + b) * 4 + op) * 4 + keep
theorem z24 {a b op keep : Nat} (hb : b < 64) (ho : op < 4) (hk : keep < 4) :
    z94 a b op keep % 4 = keep ∧
    z94 a b op keep / 4 % 4 = op ∧
    z94 a b op keep / (4 * 4 * 64) = a ∧
    z94 a b op keep / (4 * 4) % 64 = b := by
  unfold z94; omega
def normStock (mask : Word) (stock : List Word) : List Word :=
  List.rec [] (fun w _ rest => zbe (ze7 mask w) rest) stock
theorem z98 (mask : Word) (stock : List Word) :
    (normStock mask stock).toFinset = (stock.map (ze7 mask)).toFinset := by
  induction stock with
  | nil => simp [normStock]
  | cons w ws ih =>
    change (zbe (ze7 mask w) (normStock mask ws)).toFinset = _
    rw [z7b, ih]; simp
def z6e (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 4
  let a := token / (4 * 4 * 64)
  let b := (token / (4 * 4)) % 64
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := zc2 mask op x y
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, zbe w rest, (w, x, y) :: history)
def z2d (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let rest := ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)
    some (fuel - 1, zbe out rest, (out, x, y) :: history)
theorem z15 {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 4) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    z2d mask state a b op keep x y (zc2 mask op x y) =
      z6e mask (z94 a b op keep) state := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := z24 (a := a) hb hop hk
  simp only [z6e, z2d, ze5, keepEq, opEq, aEq, bEq]
def z42 (mask : Word) (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => zbe (ze7 mask (zef m w)) next) ws
theorem z73 {mask : Word} {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, zef m w = zf2 select w) :
    (z42 mask m ws).toFinset = ws.toFinset.image (fun w => ze7 mask (zf2 select w)) := by
  induction ws with
  | nil => simp [z42]
  | cons w ws ih =>
    change (zbe (ze7 mask (zef m w)) (z42 mask m ws)).toFinset = _
    rw [z7b, ih (fun u hu => agree _ (List.mem_cons_of_mem _ hu)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def zd2 (mask : Word) (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.1 == z42 mask m state.2.1
theorem z25 {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : ze8 mask goal select) (maskBounds : zf5 (fullMask rows) mask)
    {k : Nat} {S : Finset Word} (live : LiveBin mask goal k S)
    (masked : ∀ w ∈ S, zf5 mask w) :
    LiveBin mask goal k (S.image (fun w => ze7 mask (zf2 select w))) := by
  let g := zf2 select
  let f := fun w => ze7 mask (g w)
  have hmask : g mask = mask := auto.2.1
  have hxor (w : Word) : g (mask ^^^ w) = mask ^^^ g w := by dsimp only [g]; rw [zc8, auto.2.1]
  have fnrm (w : Word) : f (ze7 mask w) = f w := by
    rcases z61 mask w with h | h
    · rw [h]
    · simp only [f, h, hxor, z81]
  have injG {a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) : g a = g b → a = b :=
    zc7 select auto.1 (zb0 maskBounds ma) (zb0 maskBounds mb)
  have injF {a b : Word} (ma : zf5 mask a) (mb : zf5 mask b)
      (na : ze7 mask a = a) (nb : ze7 mask b = b) (eq : f a = f b) : a = b := by
    have hrel : g a = g b ∨ g a = mask ^^^ g b := by
      rcases z61 mask (g a) with ea | ea <;> rcases z61 mask (g b) with eb | eb
      · left; exact ea.symm.trans (eq.trans eb)
      · right; exact ea.symm.trans (eq.trans eb)
      · right
        have h1 : mask ^^^ g a = g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [z50] at this; exact this
      · left
        have h1 : mask ^^^ g a = mask ^^^ g b := ea.symm.trans (eq.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1; rw [z50, z50] at this; exact this
    rcases hrel with h1 | h1
    · exact injG ma mb h1
    · rw [← hxor] at h1
      have h2 := injG ma (zc1 mb) h1
      rw [← na, h2, z81, nb]
  have properF {a : Word} (ma : zf5 mask a) (ha : zc3 mask a) : zc3 mask (f a) := by
    apply zb3
    exact ⟨fun eq => ha.1 (injG ma (by simp [zf5]) (eq.trans (zb4 select).symm)),
      fun eq => ha.2 (injG ma (by simp [zf5]) (eq.trans hmask.symm))⟩
  have freshImage {T : Finset Word} {v : Word} (hv : v ∉ T) (mv : zf5 mask v) (nv : ze7 mask v = v)
      (ms : ∀ w ∈ T, zf5 mask w) (ns : ∀ w ∈ T, ze7 mask w = w) : f v ∉ T.image f := by
    intro hw
    obtain ⟨w, hs, eq⟩ := Finset.mem_image.mp hw
    exact hv (injF (ms w hs) mv (ns w hs) nv eq ▸ hs)
  have opImage {a b : Word} (ma : zf5 mask a) (mb : zf5 mask b) {op : Nat} (hop : op < 4) :
      ∃ op', op' < 4 ∧ f (zc2 mask op a b) = zc2 mask op' (f a) (f b) := by
    have mfa : zf5 mask (f a) := zb1 (z5d hmask ma)
    have mfb : zf5 mask (f b) := zb1 (z5d hmask mb)
    have ga_rel : g a = f a ∨ g a = mask ^^^ f a := by
      rcases z61 mask (g a) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
    have gb_rel : g b = f b ∨ g b = mask ^^^ f b := by
      rcases z61 mask (g b) with h | h
      · exact Or.inl h.symm
      · right; have := congrArg (fun z => mask ^^^ z) h; rw [z50] at this; exact this.symm
    have hstep : f (zc2 mask op a b) = ze7 mask (zf6 mask op (g a) (g b)) := by
      rw [zc2, fnrm]
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · simp [f, zf6, g, zc5]
      · simp [f, zf6, g, zdc]
      · simp [f, zf6, g, zc5, hxor]
      · simp [f, zf6, g, zc5, hxor]
    rw [hstep]
    have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;> rcases ga_rel with hga | hga <;> rcases gb_rel with hgb | hgb
    · exact ⟨0, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← za8 mfa mfb, z81]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨3, by decide, by
        rw [hga, hgb]; change ze7 mask (f a ||| (mask ^^^ f b)) = _
        have h1 : mask ^^^ ((mask ^^^ f a) &&& f b) = f a ||| (mask ^^^ f b) := by
          rw [z91 (zc1 mfa) mfb, z50]
        rw [← h1, z81]; rfl⟩
    · exact ⟨2, by decide, by
        rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) ||| f b) = _
        have h1 : mask ^^^ (f a &&& (mask ^^^ f b)) = (mask ^^^ f a) ||| f b := by
          rw [z91 mfa (zc1 mfb), z50]
        rw [← h1, z81]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) ||| (mask ^^^ f b)) = _; rw [← z91 mfa mfb, z81]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change ze7 mask (f a &&& (mask ^^^ (mask ^^^ f b))) = _; rw [z50]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← za8 mfa mfb, z81]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ (mask ^^^ f b))) = _; rw [z50]; rfl⟩
    · exact ⟨3, by decide, by rw [hga, hgb]; rfl⟩
    · exact ⟨1, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ f a) &&& (mask ^^^ f b)) = _; rw [← za8 mfa mfb, z81]; rfl⟩
    · exact ⟨0, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ (mask ^^^ f a)) &&& f b) = _; rw [z50]; rfl⟩
    · exact ⟨2, by decide, by rw [hga, hgb]; change ze7 mask ((mask ^^^ (mask ^^^ f a)) &&& (mask ^^^ f b)) = _; rw [z50]; rfl⟩
  induction live using LiveBin.ind with
  | stop hp =>
    rw [Finset.image_singleton]
    have hfg : f (ze7 mask goal) = ze7 mask goal := by
      rw [fnrm]; simp only [f, g, auto.2.2]
    change LiveBin mask goal 0 {f (ze7 mask goal)}
    rw [hfg]
    exact LiveBin.stop hp
  | @step k U a b op hop pa pb ab na nb fresh tail ih =>
    let v := zc2 mask op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : zf5 mask v := by
      apply zb1
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨a, mask ^^^ b, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inl rfl⟩
      · exact z5e (bank := [a, b]) (by simpa using And.intro ma mb)
          ⟨mask ^^^ a, b, Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    have hnew : ∀ w ∈ insert v U, zf5 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have hns : ∀ w ∈ insert a (insert b U), ze7 mask w = w := fun w hw =>
      (z95 (LiveBin.step hop pa pb ab na nb fresh tail) w hw).2
    obtain ⟨op', hop', fve⟩ := opImage ma mb hop
    have ht := ih hnew
    have hf := freshImage fresh mv (z7f mask _) masked hns
    change LiveBin mask goal (k + 1) ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveBin mask goal k (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveBin.step hop' (properF ma pa) (properF mb pb)
      (fun h => ab (injF ma mb na nb h)) (z7f mask _) (z7f mask _) hf ht
theorem z8e {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : zf5 (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, zf5 mask w)
    (ok : zd2 mask count states moves links parent token state = true)
    {k : Nat} (live : LiveBin mask goal k state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveBin mask goal k saved.2.1.toFinset := by
  unfold zd2 at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination, saved, hd, eq, finish.1, ?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, hauto, agree⟩ := valid _ _ hm
          have same : saved.2.1 = z42 mask m state.2.1 := beq_iff_eq.mp last
          rw [same, z73 (fun w hw => agree w (masked w hw))]
          exact z25 hauto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
def z40 (mask goal ngoal negGoal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains ngoal &&
      (fuel == 0 || cut state || !z90 false ws goal negGoal))
def za7 (mask goal : Word) (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!ws.contains (ze7 mask goal) &&
      (fuel == 0 || cut state || !z90 false ws goal (mask ^^^ goal)))
theorem z1f (mask goal : Word) (cut : CutCheck) (state : RowState) :
    z40 mask goal (ze7 mask goal) (mask ^^^ goal) cut state =
      za7 mask goal cut state := rfl
theorem z41 {mask goal : Word} {cut : CutCheck} {state : RowState}
    (masked : zf5 mask goal) (viable : zcb mask goal state) (noCut : cut state = false) :
    za7 mask goal cut state = false := by
  obtain ⟨fuel, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := zae live
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨eq, _⟩ := live
    have hm : ze7 mask goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [za7, fit, hm]
  have sep := z18 masked live
  simp [za7, fit, hz, sep, noCut]
def z44 (n keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1)) + 1
def z76 (n fuel token : Nat) : Bool :=
  z44 n (token % 4) > (fuel - 1) + 1
theorem z45 {mask token : Nat} {state child : RowState}
    (eval : z6e mask token state = some child)
    (wide : z76 state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let i := token / (4 * 4 * 64)
  let j := token / (4 * 4) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := zc2 mask op x y
  let a := keep.testBit 0
  let b := keep.testBit 1
  let rest := ze5 b y (ze5 a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || i ≥ j
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, zbe z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, zbe z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (zbe z rest).length > fuel - 1 + 1
  rw [z3f]
  have h1 := z71 a x ws
  have h2 := z71 b y (ze5 a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
def za0 (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧ a < b ∧ b < state.2.1.length ∧ op < 4 ∧ keep < 4 ∧
    z6e mask (z94 a b op keep) state = some child
theorem z52 {mask fuel a b op : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (hop : op < 4) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : zc3 mask (zc2 mask op x y)) (fresh : zc2 mask op x y ∉ ws) :
    z6e mask (z94 a b op keep) (fuel, ws, history) =
      some (fuel - 1, zbe (zc2 mask op x y)
        (ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)),
        (zc2 mask op x y, x, y) :: history) := by
  obtain ⟨ke, ope, aa, bb⟩ := z24 (a := a) hb64 hop hk
  simp only [z6e, ke, ope, aa, bb, hx, hy]
  simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, ze5, zc3]
theorem z4d {mask fuel k op : Nat} {x y target : Word} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel) (hop : op < 4)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : zc2 mask op x y ∉ insert x (insert y U))
    (tail : LiveBin mask target k (insert (zc2 mask op x y) U)) :
    ∃ child, za0 mask (fuel, ws, history) child ∧ zcb mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := zec xm
  have hy : ws.getD b 0 = y := zec ym
  let v := zc2 mask op x y
  have p := (z95 tail v (Finset.mem_insert_self _ _)).1
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := ze5 saveY y (ze5 saveX x ws)
  let child : RowState := (fuel - 1, zbe v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, keepLt, ?_⟩, ?_⟩
  · have eq := z52 (fuel := fuel) (history := history) hop hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨z47 (zd8 (zd8 nd saveX x) saveY y)
      (fun h => fn (zbf saveX x ws _ (zbf saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveBin mask target k (zbe v rest).toFinset
    rw [z7b, zac nd xy he]
    exact tail
theorem z4f {mask target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : zcb mask target state) :
    ze7 mask target ∈ state.2.1 ∨ ∃ child, za0 mask state child ∧ zcb mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨eq, _⟩ := live
    left
    change ws.toFinset = {ze7 mask target} at eq
    rw [← List.mem_toFinset, eq]; simp
  | succ k =>
    right
    obtain ⟨U, x, y, op, hop, eq, px, py, xy, nx, ny, fresh, tail⟩ := live
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same; apply xy; rw [← zec xm, same, zec ym]
    by_cases hord : ws.idxOf x < ws.idxOf y
    · exact z4d nd width cap hop eq xy hord fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : zc2 mask (zf3 op) y x ∉ insert y (insert x U) := by
        rw [z48 mask hop, Finset.insert_comm]; exact fresh
      have tail' : LiveBin mask target k (insert (zc2 mask (zf3 op) y x) U) := by
        rw [z48 mask hop]; exact tail
      exact z4d nd width cap (zc9 hop) eq' xy.symm (by omega) fresh' tail'
theorem z2a {mask token : Nat} {state child : RowState}
    (eval : z6e mask token state = some child)
    (masked : ∀ w ∈ state.2.1, zf5 mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, zf5 mask w := by
  obtain ⟨fuel, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 4
  let a := token / (4 * 4 * 64)
  let b := token / (4 * 4) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := zc2 mask op x y
  let rest := ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, zbe z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, zbe z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have mx : zf5 mask x := z64 masked a
  have my : zf5 mask y := z64 masked b
  have hm : zf5 mask z := by
    apply zb1
    unfold zf6
    split
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
    split
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inr rfl⟩
    split
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨x, mask ^^^ y, Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inl rfl⟩
    · exact z5e (bank := [x, y]) (by simpa using And.intro mx my)
        ⟨mask ^^^ x, y, Or.inr (Or.inr (Or.inr (by rw [z50]; simp))), Or.inr (Or.inr (Or.inl (by simp))), Or.inl rfl⟩
  intro w hw
  rcases z7a.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply zbf (keep.testBit 0) x ws w
    exact zbf (keep.testBit 1) y _ w other
def z2b (mask : Word) (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (ze7 mask (zb5 entry)))
theorem z46 {rows : Nat} (bank : List (BitVec rows))
    (g : Gate)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (hlen : g.inputs.length ≤ 2) :
    z88 (fullMask rows) (bank.map BitVec.toNat) (zbd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : z68 (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : z68 (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact z19 (by simpa [zbd, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact z19 (by simpa [zbd] using z67 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, z67 bank a, z67 bank b,
            Or.inl (by simp [zbd, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact z19 (by simpa [zbd] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact z19 (by simpa [zbd] using z67 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, z67 bank a, z67 bank b,
            Or.inr (by simp [zbd, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
def zed : GateOp → Bool
  | GateOp.not => true
  | _ => false
def countNonNot : List Gate → Nat
  | [] => 0
  | g :: rest => (if zed g.op then 0 else 1) + countNonNot rest
theorem countNonNot_le_sub {gs : List Gate}
    (h : ∃ g ∈ gs, g.op = GateOp.not) :
    countNonNot gs + 1 ≤ gs.length := by
  induction gs with
  | nil => obtain ⟨_, hm, _⟩ := h; simp at hm
  | cons g gs ih =>
    have hle : ∀ l, countNonNot l ≤ l.length := by
      intro l; induction l with
      | nil => simp [countNonNot]
      | cons x xs ihx => simp only [countNonNot, List.length_cons]; cases zed x.op <;> simp <;> omega
    obtain ⟨g', hm, hop⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [countNonNot, hop, zed, ite_true, Nat.zero_add, List.length_cons]
      have := hle gs; omega
    · have := ih ⟨g', hm, hop⟩
      simp only [countNonNot, List.length_cons]
      cases zed g.op <;> simp <;> omega
theorem hcsBuildsBin {rows : Nat} (raw : List (BitVec rows)) (bank : List Word)
    (gs : List Gate)
    (sub0 : ∀ v ∈ raw, AvBin (fullMask rows) bank v.toNat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and,
      GateOp.or,
      GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length ≤ countNonNot gs ∧ z69 (fullMask rows) bank vs ∧
      ∀ v ∈ gs.foldl hcsStep raw, AvBin (fullMask rows) (vs ++ bank) v.toNat := by
  induction gs generalizing raw bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, fun v hv => sub0 v hv⟩
  | cons g gs ih =>
    let v := zbd raw g
    have hg := hfan g List.mem_cons_self
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have avRaw (i : Nat) : AvBin (fullMask rows) bank (raw.getD i 0).toNat := by
      rw [List.getD_eq_getElem?_getD]
      cases h : raw[i]? with
      | none => exact Or.inl rfl
      | some a => exact sub0 a (List.mem_of_getElem? h)
    rcases hop with h_and | h_or | h_not
    · have gm : z88 (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        z46 raw g (Or.inl h_and) hg.2
      have gbin : ze9 (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 ha),
          z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_and, zed, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have gm : z88 (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        z46 raw g (Or.inr h_or) hg.2
      have gbin : ze9 (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 ha),
          z89 (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (za1 hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_or, zed, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact z89 (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have hv : AvBin (fullMask rows) bank v.toNat := by
        obtain ⟨op, ins⟩ := g
        simp only at h_not; subst op
        cases ins with
        | nil =>
          have : v.toNat = fullMask rows ^^^ 0 := by simpa [v, zbd] using zf9 (0 : BitVec rows)
          rw [this]; exact zce (Or.inl rfl)
        | cons a _ =>
          have : v.toNat = fullMask rows ^^^ (raw.getD a 0).toNat := by
            simpa [v, zbd] using zf9 (raw.getD a 0)
          rw [this]; exact zce (avRaw a)
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) bank u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact sub0 u hu
        · exact hv
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) bank sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨xs, ?_, built, reach⟩
      simp only [countNonNot, h_not, zed, ite_true, Nat.zero_add]; exact len
def zfa (w p : Nat) : Nat := Nat.land 1 (Nat.shiftRight w p)
theorem z8a (w p : Nat) : zfa w p = (if w.testBit p then 1 else 0) := by
  change (1 &&& (w >>> p)) = if ((1 &&& (w >>> p)) != 0) = true then 1 else 0
  have hm : (1 &&& (w >>> p)) = (w >>> p) % 2 := by
    rw [Nat.and_comm]
    exact Nat.and_one_is_mod (w >>> p)
  rw [hm]
  have hc : (w >>> p) % 2 = 0 ∨ (w >>> p) % 2 = 1 := by omega
  rcases hc with h | h <;> simp [h]
def pairsValid (mask goal : Word) : List (Nat × Nat) → Bool
  | [] => true
  | (p, n) :: ps => goal.testBit p && mask.testBit n && !goal.testBit n && pairsValid mask goal ps
def zca (ps : List (Nat × Nat)) (w : Word) : Word × Word :=
  List.rec (0, 0) (fun pn _ ih =>
    (Nat.lor (Nat.shiftLeft ih.1 1) (zfa w pn.1),
     Nat.lor (Nat.shiftLeft ih.2 1) (zfa w pn.2))) ps
theorem z87 (u : Nat) (b : Bool) (j : Nat) :
    ((u <<< 1) ||| (if b then 1 else 0)).testBit j = (if j = 0 then b else u.testBit (j - 1)) := by
  cases j with
  | zero => cases b <;> simp
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp
    cases b <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft, h1]
theorem z4e (ps : List (Nat × Nat)) (w : Word) :
    ∀ (j : Nat) (hj : j < ps.length),
      (zca ps w).1.testBit j = w.testBit (ps[j].1) ∧
      (zca ps w).2.testBit j = w.testBit (ps[j].2) := by
  induction ps with
  | nil => intro j hj; simp at hj
  | cons pn ps ih =>
    intro j hj
    rcases pn with ⟨p, n⟩
    change (((zca ps w).1 <<< 1) ||| zfa w p).testBit j = _ ∧
           (((zca ps w).2 <<< 1) ||| zfa w n).testBit j = _
    rw [z8a, z8a, z87, z87]
    cases j with
    | zero => simp
    | succ j => exact ih j (by simpa using hj)
theorem z4a {mask goal : Word} {ps : List (Nat × Nat)}
    (ok : pairsValid mask goal ps = true) :
    ∀ (j : Nat) (hj : j < ps.length),
      goal.testBit (ps[j].1) = true ∧ mask.testBit (ps[j].2) = true ∧ goal.testBit (ps[j].2) = false := by
  induction ps with
  | nil => intro j hj; simp at hj
  | cons pn ps ih =>
    intro j hj
    rcases pn with ⟨p, n⟩
    simp only [pairsValid, Bool.and_eq_true, Bool.not_eq_true'] at ok
    cases j with
    | zero => exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2⟩
    | succ j => exact ih ok.2 j (by simpa using hj)
theorem z1 {x len : Nat}
    (hne : ((!Nat.beq (Nat.land x (fullMask len)) (fullMask len)) = true)) :
    ∃ j < len, x.testBit j = false := by
  have ne : x &&& fullMask len ≠ fullMask len := by
    intro eq
    have heq : Nat.beq (Nat.land x (fullMask len)) (fullMask len) = true := Nat.beq_eq.mpr eq
    rw [heq] at hne
    cases hne
  by_contra hall
  apply ne
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < len
  · have hxj : x.testBit j = true := by
      cases hx : x.testBit j
      · exact False.elim (hall ⟨j, hj, hx⟩)
      · rfl
    simp [hj, hxj]
  · simp [hj]
def z54 (ts : List (Word × Word)) : Word × Word × Word :=
  List.rec (0, 0, 0) (fun td _ cs =>
    let col := Nat.xor td.1 td.2
    (Nat.lor cs.1 col, Nat.lor cs.2.1 (Nat.land cs.1 col), Nat.lor cs.2.2 (Nat.land cs.2.1 col))) ts
def z9c (j : Nat) : List (Word × Word) → Nat
  | [] => 0
  | (u, d) :: ts => (if (u ^^^ d).testBit j then 1 else 0) + z9c j ts
theorem z14 (ts : List (Word × Word)) (j : Nat) :
    (z54 ts).1.testBit j = decide (1 ≤ z9c j ts) ∧
    (z54 ts).2.1.testBit j = decide (2 ≤ z9c j ts) ∧
    (z54 ts).2.2.testBit j = decide (3 ≤ z9c j ts) := by
  induction ts with
  | nil => simp [z54, z9c]
  | cons td ts ih =>
    rcases td with ⟨u, d⟩
    obtain ⟨h1, h2, h3⟩ := ih
    let col := u ^^^ d
    change ((z54 ts).1 ||| col).testBit j = _ ∧
           ((z54 ts).2.1 ||| ((z54 ts).1 &&& col)).testBit j = _ ∧
           ((z54 ts).2.2 ||| ((z54 ts).2.1 &&& col)).testBit j = _
    simp only [z9c, col, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
    by_cases hb : (u ^^^ d).testBit j = true
    · have hcases : z9c j ts = 0 ∨ z9c j ts = 1 ∨ z9c j ts = 2 ∨ 3 ≤ z9c j ts := by omega
      rcases hcases with c0 | c1 | c2 | c3
      · simp [hb, c0]
      · simp [hb, c1]
      · simp [hb, c2]
      · have p1 : 1 ≤ z9c j ts := by omega
        have p2 : 2 ≤ z9c j ts := by omega
        have p3 : 3 ≤ 1 + z9c j ts := by omega
        have p2' : 2 ≤ 1 + z9c j ts := by omega
        have p1' : 1 ≤ 1 + z9c j ts := by omega
        simp [hb, c3, p1, p2, p3, p2', p1']
    · have hbf : (u ^^^ d).testBit j = false := Bool.eq_false_iff.mpr hb
      simp [hbf]
def z84 (ps : List (Nat × Nat)) (j : Nat) : List Word → Nat
  | [] => 0
  | w :: ws =>
    let t := zca ps w
    (if (t.1 ^^^ t.2).testBit j then 1 else 0) + z84 ps j ws
theorem z1b (ps : List (Nat × Nat)) (j : Nat) (ws : List Word) :
    z9c j (ws.map (zca ps)) = z84 ps j ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [z9c, z84, ih]
theorem z66 (ps : List (Nat × Nat)) (j : Nat) :
    ∀ {ws : List Word} {x : Word}, x ∈ ws →
      z84 ps j (ws.erase x) + (if ((zca ps x).1 ^^^ (zca ps x).2).testBit j then 1 else 0) =
        z84 ps j ws := by
  intro ws
  induction ws with
  | nil => intro _ h; cases h
  | cons w ws ih =>
    intro x hx
    rw [List.erase_cons]
    by_cases hwx : w == x
    · have eq : w = x := beq_iff_eq.mp hwx
      subst eq
      simp [z84, Nat.add_comm]
    · simp only [hwx, Bool.false_eq_true, ite_false, z84]
      have hx' : x ∈ ws := (List.mem_cons.mp hx).resolve_left (fun e => by simp [e] at hwx)
      have step := ih hx'
      omega
theorem z33 (ps : List (Nat × Nat)) (j : Nat) {ws : List Word} {a b : Nat} {ka kb : Bool}
    (nd : ws.Nodup) (hab : a < b) (hb : b < ws.length) :
    z84 ps j (ze5 kb (ws.getD b 0) (ze5 ka (ws.getD a 0) ws)) +
      (if !ka && ((zca ps (ws.getD a 0)).1 ^^^ (zca ps (ws.getD a 0)).2).testBit j then 1 else 0) +
      (if !kb && ((zca ps (ws.getD b 0)).1 ^^^ (zca ps (ws.getD b 0)).2).testBit j then 1 else 0) =
      z84 ps j ws := by
  have ha : a < ws.length := Nat.lt_trans hab hb
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  have hy : y ∈ ws := by simp [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
  have hxy : x ≠ y := by
    intro same
    have eq1 : ws[a] = ws[b] := by
      simpa [x, y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using same
    exact Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff nd).mp eq1)
  have hy_in : y ∈ ze5 ka x ws := by
    cases ka with
    | true => exact hy
    | false => exact (List.mem_erase_of_ne hxy.symm).mpr hy
  have s1 : z84 ps j (ze5 ka x ws) +
      (if !ka && ((zca ps x).1 ^^^ (zca ps x).2).testBit j then 1 else 0) =
      z84 ps j ws := by
    cases ka with
    | true => simp [ze5]
    | false => simpa [ze5] using z66 ps j hx
  have s2 : z84 ps j (ze5 kb y (ze5 ka x ws)) +
      (if !kb && ((zca ps y).1 ^^^ (zca ps y).2).testBit j then 1 else 0) =
      z84 ps j (ze5 ka x ws) := by
    cases kb with
    | true => simp [ze5]
    | false => simpa [ze5] using z66 ps j hy_in
  dsimp only [x, y] at s1 s2
  omega
theorem zab {α β : Type} (f : α → β) (ws : List α) (d0 : α) (d1 : β) {i : Nat} (hi : i < ws.length) :
    (ws.map f).getD i d1 = f (ws.getD i d0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
theorem z0 {ps : List (Nat × Nat)} {ws : List Word} {a b j : Nat} {ka kb : Bool}
    (nd : ws.Nodup) (hab : a < b) (hb : b < ws.length)
    (hrest :
      (let tags := ws.map (zca ps)
       let cs := z54 tags
       let xs := tags.getD a (0, 0)
       let ys := tags.getD b (0, 0)
       let dx := if ka then 0 else (xs.1 ^^^ xs.2)
       let dy := if kb then 0 else (ys.1 ^^^ ys.2)
       cs.2.2 ||| (cs.2.1 ^^^ (cs.2.1 &&& dx &&& dy)) ||| (cs.1 ^^^ (cs.1 &&& (dx ||| dy)))).testBit j = false) :
    z84 ps j (ze5 kb (ws.getD b 0) (ze5 ka (ws.getD a 0) ws)) = 0 := by
  have ha : a < ws.length := Nat.lt_trans hab hb
  have hxa : (ws.map (zca ps)).getD a (0, 0) = zca ps (ws.getD a 0) :=
    zab (zca ps) ws 0 (0, 0) ha
  have hyb : (ws.map (zca ps)).getD b (0, 0) = zca ps (ws.getD b 0) :=
    zab (zca ps) ws 0 (0, 0) hb
  obtain ⟨hc1, hc2, hc3⟩ := z14 (ws.map (zca ps)) j
  rw [z1b] at hc1 hc2 hc3
  have hkp := z33 ps j (ka := ka) (kb := kb) nd hab hb
  dsimp only at hrest
  rw [hxa, hyb] at hrest
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hc1, hc2, hc3] at hrest
  generalize hba_eq : ((zca ps (ws.getD a 0)).1 ^^^ (zca ps (ws.getD a 0)).2).testBit j = ba at hkp
  generalize hbb_eq : ((zca ps (ws.getD b 0)).1 ^^^ (zca ps (ws.getD b 0)).2).testBit j = bb at hkp
  have hdx : (if ka then 0 else (zca ps (ws.getD a 0)).1 ^^^ (zca ps (ws.getD a 0)).2).testBit j = (!ka && ba) := by
    cases ka
    · simpa using hba_eq
    · simp
  have hdy : (if kb then 0 else (zca ps (ws.getD b 0)).1 ^^^ (zca ps (ws.getD b 0)).2).testBit j = (!kb && bb) := by
    cases kb
    · simpa using hbb_eq
    · simp
  rw [hdx, hdy] at hrest
  have hsc : z84 ps j ws = 0 ∨ z84 ps j ws = 1 ∨ z84 ps j ws = 2 ∨ 3 ≤ z84 ps j ws := by omega
  rcases hsc with c0 | c1 | c2 | c3
  · omega
  · simp only [c1] at hrest hkp
    cases ka <;> cases kb <;> cases ba <;> cases bb <;> simp_all
  · simp only [c2] at hrest hkp
    cases ka <;> cases kb <;> cases ba <;> cases bb <;> simp_all
  · have p3 : decide (3 ≤ z84 ps j ws) = true := decide_eq_true c3
    simp [p3] at hrest
theorem z12 {ps : List (Nat × Nat)} {j : Nat} (hj : j < ps.length) :
    ∀ {ws : List Word}, z84 ps j ws = 0 →
      ∀ w ∈ ws, ze1 (ps[j].1) (ps[j].2) w := by
  intro ws
  induction ws with
  | nil => intro _ _ hw; cases hw
  | cons v vs ih =>
    intro h0 w hw
    simp only [z84] at h0
    have hv0 : ((zca ps v).1 ^^^ (zca ps v).2).testBit j = false := by
      cases h : ((zca ps v).1 ^^^ (zca ps v).2).testBit j <;> simp_all
    have hvs0 : z84 ps j vs = 0 := by omega
    rcases List.mem_cons.mp hw with rfl | hmem
    · obtain ⟨t1, t2⟩ := z4e ps w j hj
      rw [Nat.testBit_xor, t1, t2] at hv0
      unfold ze1
      by_cases b1 : w.testBit (ps[j].1) = true <;> by_cases b2 : w.testBit (ps[j].2) = true <;> simp_all
    · exact ih hvs0 w hmem
theorem z39 {mask : Word} {ps : List (Nat × Nat)} {x y : Word} {op j : Nat}
    (hop : op < 4) (hj : j < ps.length)
    (hmp : mask.testBit (ps[j].1) = true) (hmn : mask.testBit (ps[j].2) = true)
    (hout : ((zf6 (fullMask ps.length) op (zca ps x).1 (zca ps y).1) ^^^
             (zf6 (fullMask ps.length) op (zca ps x).2 (zca ps y).2)).testBit j = false) :
    ze1 (ps[j].1) (ps[j].2) (zc2 mask op x y) := by
  obtain ⟨xu, xd⟩ := z4e ps x j hj
  obtain ⟨yu, yd⟩ := z4e ps y j hj
  have hfj : (fullMask ps.length).testBit j = true := by
    rw [fullMask, Nat.testBit_two_pow_sub_one]; simp [hj]
  have hraw : (zf6 mask op x y).testBit (ps[j].1) = (zf6 mask op x y).testBit (ps[j].2) := by
    have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl <;>
      simp only [zf6, beq_iff_eq] at hout ⊢ <;>
      simp only [ite_true, Nat.testBit_xor, Nat.testBit_and, xu, xd, yu, yd] at hout ⊢ <;>
      by_cases bx1 : x.testBit (ps[j].1) = true <;> by_cases bx2 : x.testBit (ps[j].2) = true <;>
      by_cases by1 : y.testBit (ps[j].1) = true <;> by_cases by2 : y.testBit (ps[j].2) = true <;>
      simp_all [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hfj, hmp, hmn]
  unfold zc2 ze7 ze1
  split
  · exact hraw
  · simp [Nat.testBit_xor, hmp, hmn, hraw]
def zb8 (ps : List (Nat × Nat)) (ws : List Word) : List DagSignals :=
  List.rec [] (fun w _ tail => zca ps w :: tail) ws
theorem z72 (ps : List (Nat × Nat)) (ws : List Word) :
    zb8 ps ws = ws.map (zca ps) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change zca ps w :: zb8 ps ws = zca ps w :: ws.map (zca ps)
    rw [ih]
def z5 (mask goal : Word) (ps : List (Nat × Nat)) (cut : CutCheck)
    (fastRef slowRef : Nat → RowState → Bool) (state : RowState) : Bool :=
  let (fuel, ws, _) := state
  let n := ws.length
  dagForceWord (z99 mask goal) (fun ngoal =>
    dagForceWord (Nat.xor mask goal) (fun negGoal =>
      dagForceWord (fullMask ps.length) (fun full =>
        z6f (zb8 ps ws) (fun tags =>
          let cs0 := z54 tags
          dagForceWord cs0.1 (fun c1 =>
            dagForceWord cs0.2.1 (fun c2 =>
              dagForceWord cs0.2.2 (fun c3 =>
                (n ≤ 64) && !ws.contains ngoal &&
                treeBlock 0 n (fun a =>
                  let xs0 := tags.getD a (0, 0)
                  dagForceWord xs0.1 (fun xu =>
                    dagForceWord xs0.2 (fun xd =>
                      dagForceWord (Nat.xor xu xd) (fun xC =>
                        treeBlock (a + 1) (n - (a + 1)) (fun b =>
                          let ys0 := tags.getD b (0, 0)
                          dagForceWord ys0.1 (fun yu =>
                            dagForceWord ys0.2 (fun yd =>
                              dagForceWord (Nat.xor yu yd) (fun yC =>
                                treeBlock 0 4 (fun op =>
                                  dagForceWord (Nat.xor (zf6 full op xu yu) (zf6 full op xd yd)) (fun outC =>
                                    treeBlock 0 4 (fun keep =>
                                      let ka := Nat.beq (Nat.land keep 1) 1
                                      let kb := Nat.beq (Nat.land keep 2) 2
                                      let nAfter := n - (if ka then 0 else 1) - (if kb then 0 else 1) + 1
                                      if Nat.blt fuel nAfter then true
                                      else
                                        let dx := if ka then 0 else xC
                                        let dy := if kb then 0 else yC
                                        let rest := Nat.lor (Nat.lor c3 (Nat.xor c2 (Nat.land (Nat.land c2 dx) dy)))
                                          (Nat.xor c1 (Nat.land c1 (Nat.lor dx dy)))
                                        if !Nat.beq (Nat.land (Nat.lor rest outC) full) full then true
                                        else
                                          let x := ws.getD a 0
                                          let y := ws.getD b 0
                                          dagForceWord (z60 mask op x y) (fun out =>
                                            if Nat.beq out 0 || Nat.beq out mask || ws.contains out then true
                                            else match z2d mask state a b op keep x y out with
                                            | none => true
                                            | some (cf, cws, chist) =>
                                              z70 cws (fun forced =>
                                                let child := (cf, forced, chist)
                                                let tok := z94 a b op keep
                                                fastRef tok child ||
                                                  z40 mask goal ngoal negGoal cut child ||
                                                  slowRef tok child))))))))))))))))))))
theorem zad {keep : Nat} (hk : keep < 4) :
    Nat.beq (Nat.land keep 1) 1 = keep.testBit 0 ∧
    Nat.beq (Nat.land keep 2) 2 = keep.testBit 1 := by
  have h : keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide
theorem z16 {mask goal : Word} {ps : List (Nat × Nat)} {a b op keep : Nat}
    {state child : RowState}
    (masked : zf5 mask goal) (pvalid : pairsValid mask goal ps = true)
    (viable : zcb mask goal child) (nd : state.2.1.Nodup)
    (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4)
    (eval : z2d mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0)
      (zc2 mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) = some child) :
    (let ws := state.2.1
     let full := fullMask ps.length
     let tags := ws.map (zca ps)
     let cs := z54 tags
     let xs := tags.getD a (0, 0)
     let ys := tags.getD b (0, 0)
     let outC := Nat.xor (zf6 full op xs.1 ys.1) (zf6 full op xs.2 ys.2)
     let dx := if keep.testBit 0 then 0 else Nat.xor xs.1 xs.2
     let dy := if keep.testBit 1 then 0 else Nat.xor ys.1 ys.2
     let rest := Nat.lor (Nat.lor cs.2.2 (Nat.xor cs.2.1 (Nat.land (Nat.land cs.2.1 dx) dy)))
       (Nat.xor cs.1 (Nat.land cs.1 (Nat.lor dx dy)))
     !Nat.beq (Nat.land (Nat.lor rest outC) full) full) = false := by
  rcases state with ⟨fuel, ws, history⟩
  dsimp only at nd hb eval ⊢
  apply Bool.eq_false_iff.mpr
  intro killed
  obtain ⟨j, hj, hbit⟩ := z1 killed
  change (let tags := ws.map (zca ps)
          let cs := z54 tags
          let xs := tags.getD a (0, 0)
          let ys := tags.getD b (0, 0)
          let outC := (zf6 (fullMask ps.length) op xs.1 ys.1) ^^^ (zf6 (fullMask ps.length) op xs.2 ys.2)
          let dx := if keep.testBit 0 then 0 else (xs.1 ^^^ xs.2)
          let dy := if keep.testBit 1 then 0 else (ys.1 ^^^ ys.2)
          let rest := cs.2.2 ||| (cs.2.1 ^^^ (cs.2.1 &&& dx &&& dy)) ||| (cs.1 ^^^ (cs.1 &&& (dx ||| dy)))
          (rest ||| outC).testBit j) = false at hbit
  dsimp only at hbit
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hbit
  obtain ⟨hrest, hout⟩ := hbit
  have ha : a < ws.length := Nat.lt_trans hab hb
  have hxa : (ws.map (zca ps)).getD a (0, 0) = zca ps (ws.getD a 0) :=
    zab (zca ps) ws 0 (0, 0) ha
  have hyb : (ws.map (zca ps)).getD b (0, 0) = zca ps (ws.getD b 0) :=
    zab (zca ps) ws 0 (0, 0) hb
  rw [hxa, hyb] at hout
  obtain ⟨hp, hmn, hn⟩ := z4a pvalid j hj
  have hmp : mask.testBit (ps[j].1) = true := z62 masked hp
  have h0 := z0 nd hab hb hrest
  have hall_rest := z12 hj h0
  have hout_ag := z39 (mask := mask) hop hj hmp hmn hout
  let x := ws.getD a 0
  let y := ws.getD b 0
  let out := zc2 mask op x y
  let bad : Bool := fuel == 0 || b ≥ ws.length || a ≥ b
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := ze5 (keep.testBit 1) y (ze5 (keep.testBit 0) x ws)
  change (if bad then none else if stale then none else
    some (fuel - 1, zbe out bank, (out, x, y) :: history)) = some child at eval
  by_cases hbad : bad = true
  · simp [hbad] at eval
  by_cases hst : stale = true
  · simp [hbad, hst] at eval
  have eqc : (fuel - 1, zbe out bank, (out, x, y) :: history) = child := by simpa [hbad, hst] using eval
  subst child
  obtain ⟨_, k, _, live⟩ := viable
  have hgoal := z7c live (hmp.trans hmn.symm) (fun w hw => by
    have hmem : w = out ∨ w ∈ bank := z7a.mp (List.mem_toFinset.mp hw)
    rcases hmem with rfl | hbmem
    · exact hout_ag
    · exact hall_rest w hbmem)
  unfold ze1 at hgoal
  rw [hp, hn] at hgoal
  exact Bool.noConfusion hgoal
theorem z2c {mask goal : Word} {ps : List (Nat × Nat)} {cut : CutCheck}
    {fastRef slowRef : Nat → RowState → Bool} {state child : RowState} {a b op keep : Nat}
    (checked : z5 mask goal ps cut fastRef slowRef state = true)
    (pvalid : pairsValid mask goal ps = true)
    (ha : a < state.2.1.length) (hab : a < b) (hb : b < state.2.1.length) (hop : op < 4) (hk : keep < 4)
    (eval : z6e mask (z94 a b op keep) state = some child)
    (masked : zf5 mask goal) (viable : zcb mask goal child) (nd : state.2.1.Nodup)
    (openChild : za7 mask goal cut child = false) :
    (fastRef (z94 a b op keep) child || slowRef (z94 a b op keep) child) = true := by
  have narrow : Nat.blt state.1 (state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hlt : state.1 < state.2.1.length - (if keep.testBit 0 then 0 else 1) - (if keep.testBit 1 then 0 else 1) + 1 := Nat.blt_eq.mp h
    have hb64 : b < 64 := by
      rcases state with ⟨_, sws, _⟩
      dsimp only at hb
      simp only [z5, z55, z3d, z72, z49, Bool.and_eq_true, decide_eq_true_eq] at checked
      omega
    obtain ⟨ke, _, _, _⟩ := z24 (a := a) hb64 hop hk
    have hpos : 0 < state.1 := by
      rcases state with ⟨sf, sws, shist⟩
      by_contra! hz
      have h0 : sf = 0 := by omega
      subst h0
      simp [z6e] at eval
    have hwide : z76 state.2.1.length state.1 (z94 a b op keep) = true := by
      simp only [z76, z44, ke, decide_eq_true_eq]
      omega
    have tooMany := z45 eval hwide
    obtain ⟨f, w, path⟩ := child
    simp [za7, tooMany] at openChild
  rcases state with ⟨sfuel, sws, shist⟩
  dsimp only at ha hb nd eval narrow ⊢
  simp only [z5, z55, z3d, z72, z49, z2f, Bool.and_eq_true, decide_eq_true_eq] at checked
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  have atB := treeBlock_at atA (i := b) (by omega) (by omega)
  have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
  have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
  obtain ⟨hka, hkb⟩ := zad hk
  have fields := z15 (mask := mask) (state := (sfuel, sws, shist)) (a := a) (b := b) (op := op)
    (keep := keep) (by omega) hop hk
  have direct := fields.trans eval
  have early := z16 (keep := keep) masked pvalid viable nd hab hb hop direct
  have notStale : (Nat.beq (zc2 mask op (sws.getD a 0) (sws.getD b 0)) 0 ||
      Nat.beq (zc2 mask op (sws.getD a 0) (sws.getD b 0)) mask ||
      sws.contains (zc2 mask op (sws.getD a 0) (sws.getD b 0))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hs
    dsimp only [z2d] at hs direct
    change (zc2 mask op (sws.getD a 0) (sws.getD b 0) == 0 ||
      zc2 mask op (sws.getD a 0) (sws.getD b 0) == mask ||
      sws.contains (zc2 mask op (sws.getD a 0) (sws.getD b 0))) = true at hs
    by_cases hbad : (sfuel == 0 || b ≥ sws.length || a ≥ b) = true
    · simp only [hbad, ite_true] at direct; cases direct
    · simp only [Bool.not_eq_true] at hbad
      simp only [hbad, Bool.false_eq_true, ite_false, hs, ite_true] at direct
      cases direct
  rcases child with ⟨cf, cws, chist⟩
  dsimp only at atKeep early
  have hneg : Nat.xor mask goal = mask ^^^ goal := rfl
  simpa only [hka, hkb, hneg, narrow, early, z55, notStale, Bool.false_eq_true, ite_false, fields, eval,
    z3e, z1f, openChild, Bool.or_false, Bool.false_or] using atKeep
def z27 (mask : Word) : List Word → Bool
  | [] => true
  | [w] => Nat.beq (Nat.land w mask) w
  | a :: b :: rest => Nat.blt a b && Nat.beq (Nat.land a mask) a && z27 mask (b :: rest)
theorem z9 {mask : Word} : ∀ {ws : List Word},
    z27 mask ws = true → List.Pairwise (· < ·) ws ∧ ∀ w ∈ ws, zf5 mask w
  | [], _ => ⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | [w], h => ⟨List.pairwise_singleton _ _, fun x hx => by
      rcases List.mem_singleton.mp hx with rfl; exact Nat.beq_eq.mp h⟩
  | a :: b :: rest, h => by
    simp only [z27, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨pw, hm⟩ := z9 h.2
    have hall : ∀ x ∈ b :: rest, a < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact h.1.1
      · exact Nat.lt_trans h.1.1 ((List.pairwise_cons.mp pw).1 x hxr)
    refine ⟨List.pairwise_cons.mpr ⟨hall, pw⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxb
    · exact h.1.2
    · exact hm x hxb
theorem z10 {mask : Word} {ws : List Word} (ok : z27 mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, zf5 mask w := by
  obtain ⟨pw, hm⟩ := z9 ok
  exact ⟨pw.imp (fun h => Nat.ne_of_lt h), hm⟩
def z8f : Nat → RowState → Bool := fun _ _ => false
def z20 (mask goal : Word) (ps : List (Nat × Nat)) (cut : CutCheck) :
    Nat → Nat → RowState → Bool
  | 0, _, _ => false
  | d + 1, _, (fuel, ws, history) =>
    z70 ws (fun forced =>
      z27 mask forced &&
        z5 mask goal ps cut z8f
          (z20 mask goal ps cut d) (fuel, forced, history))
theorem z7 {mask goal : Word} {ps : List (Nat × Nat)} {cut : CutCheck}
    (goalMask : zf5 mask goal) (pvalid : pairsValid mask goal ps = true)
    (cutSound : ∀ s, zcb mask goal s → cut s = false) :
    ∀ d tok state, zcb mask goal state → z20 mask goal ps cut d tok state = false := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro tok s viable
    apply Bool.eq_false_iff.mpr
    intro checked
    rcases s with ⟨sf, sws, sh⟩
    simp only [z20, z3e, Bool.and_eq_true] at checked
    obtain ⟨nd, _⟩ := z10 checked.1
    have ok := checked.2
    have scanned := ok
    simp only [z5, z55, z3d, z72, z49, Bool.and_eq_true, decide_eq_true_eq] at scanned
    rcases z4f scanned.1.1 viable with hit | ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩, cv⟩
    · simpa [hit] using scanned.1.2
    · have r := z2c ok pvalid ha hab hb hop hk eval goalMask cv nd
        (z41 goalMask cv (cutSound _ cv))
      simp only [z8f, Bool.false_or] at r
      exact Bool.noConfusion ((ih _ _ cv).symm.trans r)
def dagCheckNodeFastBin (mask goal : Word) (ps : List (Nat × Nat)) (nodeBounds : Nat → List Bound)
    (count microDepth : Nat) (states : Nat → Option RowState) (moves : Array WordMove)
    (linkList : DagLinkList) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) =>
    dagForceWord goal (fun goal' =>
      z6 goal' (nodeBounds i) (fun activeBounds =>
        z38 (linkList (i + 1)) (fun nlinks =>
          z70 ws (fun forced =>
            let cut := zb activeBounds
            z27 mask forced && z5 mask goal' ps cut
              (zd2 mask count states moves (fun _ t => za6 nlinks t) 0)
              (z20 mask goal' ps cut microDepth)
              (fuel, forced, history)))))
theorem z1d {mask goal : Word} {ps : List (Nat × Nat)} {width count microDepth : Nat}
    {states : Nat → Option RowState} {nodeBounds : Nat → List Bound} {moves : Array WordMove}
    {linkList : DagLinkList}
    (maskBounds : zf5 (fullMask width) mask)
    (goalMask : zf5 mask goal)
    (pvalid : pairsValid mask goal ps = true)
    (cutSound : ∀ i s, zcb mask goal s →
      zb (((nodeBounds i).filter (z37 goal)).map
        (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeFastBin mask goal ps nodeBounds count microDepth
      states moves linkList) = true) :
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNodeFastBin mask goal ps nodeBounds count microDepth states moves linkList i = true at checked
    simp only [dagCheckNodeFastBin, stateEq, z55, z2, z1e,
      z3e, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := z10 checked.1
    have ok := checked.2
    have viable : zcb mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [z5, z55, z3d, z72, z49, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases z4f wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a, b, op, keep, ha, hab, hb, hop, hk, eval⟩ := possible
    have r := z2c ok pvalid ha hab hb hop hk eval goalMask cv nd
      (z41 goalMask cv (cutSound i _ cv))
    rw [z7 goalMask pvalid (cutSound i) microDepth _ _ cv, Bool.or_false] at r
    have ⟨less, cm⟩ := z2a eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := z8e maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
def dagCheckRootsFastBin (mask goal : Word) (rootBounds : List Bound)
    (witnesses : List Witness) (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (linkList : DagLinkList) (nstock : List Word)
    (nsPow fuel : Nat) : Bool :=
  dagForceWord goal (fun goal' =>
    dagForceWord (z99 mask goal') (fun ngoal =>
      dagForceWord (Nat.xor mask goal') (fun negGoal =>
        z6 goal' rootBounds (fun activeBounds =>
          z38 (linkList 0) (fun rlinks =>
            let cut := zb activeBounds
            let ref := zd2 mask count states moves (fun _ t => za6 rlinks t) 0
            treeBlock 0 nsPow (fun tok =>
              let s := zdd nstock fuel tok
              !z2b mask witnesses s.2.1 ||
                z40 mask goal' ngoal negGoal cut s ||
                ref tok s))))))
theorem lowerDagFastBin {nsPow : Nat} {mask goal : Word} {ps : List (Nat × Nat)} {width fuel count microDepth : Nat}
    {stock : List Word} {states : Nat → Option RowState} {moves : Array WordMove} {linkList : DagLinkList}
    {bounds : List Bound} {nodeBounds : Nat → List Bound} {witnesses : List Witness}
    (hnp : nsPow = 2 ^ (normStock mask stock).length)
    (maskBounds : zf5 (fullMask width) mask)
    (goalMask : zf5 mask goal) (proper : zc3 mask goal)
    (pvalid : pairsValid mask goal ps = true)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, zf5 mask w)
    (nstockNd : (normStock mask stock).Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : KnownBin bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (rootCheck : dagCheckRootsFastBin mask goal (nodeBounds count) witnesses count states moves linkList
      (normStock mask stock) nsPow fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeFastBin mask goal ps nodeBounds
      count microDepth states moves linkList) = true) :
    BinLower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, S, hk, live, sub⟩ := z59 stockMasked build hit proper
  let nstock := normStock mask stock
  have included : S ⊆ nstock.toFinset := by
    intro w hw; rw [z98, List.mem_toFinset]; exact sub w hw
  obtain ⟨token, tokenBound, eq⟩ := zde nstock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := zdd nstock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : zcb mask goal state := ⟨(z4c nstock token).nodup nstockNd, k, by change k ≤ fuel; omega, by rwa [eq']⟩
  have nodeCutOpen (i : Nat) (s : RowState) (h : zcb mask goal s) :
      zb (((nodeBounds i).filter (z37 goal)).map
        (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2))) s = false :=
    z3
      (fun b hb => known b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => submasks b (nodeSub i b (List.mem_filter.mp hb).1))
      (fun b hb => (List.mem_filter.mp hb).2) h
  have openRoot := z41 goalMask v (nodeCutOpen count _ v)
  have allowed : z2b mask witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr; intro entry mem; apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']; exact z11 (List.all_eq_true.mp essential entry mem) sub live
  unfold dagCheckRootsFastBin at rootCheck
  simp only [z55, z49, z2, z1e] at rootCheck
  have tokLt : token < 0 + nsPow := by change nsPow = 2 ^ nstock.length at hnp; omega
  have checked := treeBlock_at rootCheck (Nat.zero_le token) tokLt
  have hneg : Nat.xor mask goal = mask ^^^ goal := rfl
  rw [hneg, z1f] at checked
  change (!z2b mask witnesses state.2.1 ||
    za7 mask goal (zb (((nodeBounds count).filter (z37 goal)).map
      (fun b => (b.1, b.2.1.map (ze7 b.1), b.2.2.1, b.2.2.2)))) state ||
    zd2 mask count states moves (fun _ t => za6 (linkList 0) t) 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := z1d maskBounds goalMask pvalid nodeCutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveBin mask goal k state.2.1.toFinset := by rwa [eq']
  have nstockMasked : ∀ w ∈ nstock, zf5 mask w := by
    intro w hw
    have h1 : w ∈ nstock.toFinset := List.mem_toFinset.mpr hw
    rw [z98, List.mem_toFinset] at h1
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp h1
    exact zb1 (stockMasked orig omem)
  have stateMask : ∀ w ∈ state.2.1, zf5 mask w := fun w hw => nstockMasked _ ((z4c nstock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := z8e maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k fits plan
inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α
def btreeGet {α : Type} : BTree α → Nat → Option α
  | .leaf, _ => none
  | .node v l r, i =>
    if Nat.beq i 0 then some v
    else if Nat.beq (Nat.land i 1) 1 then btreeGet l (Nat.shiftRight i 1)
    else btreeGet r (Nat.shiftRight (i - 1) 1)
def zcf {α β : Type} : BTree α → Nat → α → (BTree α → β) → β
  | .leaf, _, v, k => k (.node v .leaf .leaf)
  | .node w l r, i, v, k =>
    if Nat.beq i 0 then k (.node v l r)
    else if Nat.beq (Nat.land i 1) 1 then
      zcf l (Nat.shiftRight i 1) v (fun l' => k (.node w l' r))
    else
      zcf r (Nat.shiftRight (i - 1) 1) v (fun r' => k (.node w l r'))
def zaa {α : Type} (words : List Word) (cont : List Word → α) : α :=
  (List.rec (motive := fun _ => (List Word → α) → α) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem z79 {α : Type} (words : List Word) (cont : List Word → α) :
    zaa words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => zaa ws (fun rest => cont (v :: rest))) = _
    rw [z55, ih]
def z93 {α : Type} (bs : List Bound) (cont : List Bound → α) : α :=
  (List.rec (motive := fun _ => (List Bound → α) → α) (fun k => k [])
    (fun b _ next k =>
      dagForceWord b.1 (fun m' =>
        zaa b.2.1 (fun st' =>
          dagForceWord b.2.2.1 (fun lo' =>
            dagForceWord b.2.2.2 (fun g' =>
              next (fun rest => k ((m', st', lo', g') :: rest))))))) bs) cont
theorem z5a {α : Type} (bs : List Bound) (cont : List Bound → α) :
    z93 bs cont = cont bs := by
  induction bs generalizing cont with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨m, st, lo, g⟩
    change dagForceWord m (fun m' => zaa st (fun st' =>
      dagForceWord lo (fun lo' => dagForceWord g (fun g' =>
        z93 bs (fun rest => cont ((m', st', lo', g') :: rest)))))) = _
    rw [z55, z79, z55, z55, ih]
def z3a {α : Type} (mask : Word) (tok : Nat) (st : RowState) (k : Option RowState → α) : α :=
  let (fuel, ws, hist) := st
  let keep := Nat.land tok 3
  let op := Nat.land (Nat.shiftRight tok 2) 3
  let b := Nat.land (Nat.shiftRight tok 4) 63
  let a := Nat.shiftRight tok 10
  if Nat.beq fuel 0 || !Nat.blt b ws.length || !Nat.blt a b then k none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    dagForceWord (z60 mask op x y) (fun w =>
      if Nat.beq w 0 || Nat.beq w mask || ws.contains w then k none
      else
        let rest1 := if Nat.beq (Nat.land keep 1) 1 then ws else ws.erase x
        let rest2 := if Nat.beq (Nat.land keep 2) 2 then rest1 else rest1.erase y
        zaa (zbe w rest2) (fun cws =>
          dagForceWord (fuel - 1) (fun cf =>
            k (some (cf, cws, (w, x, y) :: hist)))))
def za5 (c : Nat) : Nat := Nat.shiftRight c 8 * 1024 + Nat.land c 255
def z8b {α : Type} (mask : Word) (nstock : List Word) (nsPow fuel pw fw : Nat) :
    Nat → Nat → Nat → BTree RowState → (BTree RowState → α) → α
  | 0, _, _, stT, k => k stT
  | rem + 1, j, fpk, stT, k =>
    let e := Nat.land fpk (fullMask fw)
    let par := Nat.land e (fullMask pw)
    dagForceWord (za5 (Nat.shiftRight e pw)) (fun ftok =>
      dagForceWord (Nat.shiftRight fpk fw) (fun fpk' =>
        if Nat.beq par 0 then
          if Nat.blt ftok nsPow then
            zaa (zdd nstock fuel ftok).2.1 (fun rws =>
              zcf stT j (fuel, rws, []) (fun stT' =>
                z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT' k))
          else z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT k
        else
          match btreeGet stT (par - 1) with
          | none => z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT k
          | some pst =>
            z3a mask ftok pst (fun optSt =>
              match optSt with
              | none => z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT k
              | some st =>
                zcf stT j st (fun stT' =>
                  z8b mask nstock nsPow fuel pw fw rem (j + 1) fpk' stT' k))))
def buildStRangeK {α : Type} (mask : Word) (nstock : List Word) (nsPow fuel pw fw : Nat) :
    Nat → Nat → Nat → Nat → BTree RowState → (BTree RowState → α) → α
  | 0, rem, j, fpk, stT, k => z8b mask nstock nsPow fuel pw fw rem j fpk stT k
  | fuelD + 1, rem, j, fpk, stT, k =>
    if Nat.ble rem 8 then
      z8b mask nstock nsPow fuel pw fw rem j fpk stT k
    else
      let h := rem / 2
      let wL := fw * h
      dagForceWord (Nat.land fpk (fullMask wL)) (fun fpkL =>
        dagForceWord (Nat.shiftRight fpk wL) (fun fpkR =>
          buildStRangeK mask nstock nsPow fuel pw fw fuelD h j fpkL stT (fun stT' =>
            buildStRangeK mask nstock nsPow fuel pw fw fuelD (rem - h) (j + h) fpkR stT' k)))
def ze0 {α β : Type} : BTree α → (BTree α → β) → β
  | .leaf, k => k .leaf
  | .node v l r, k => k (.node v l r)
theorem z9f {α β : Type} (t : BTree α) (k : BTree α → β) : ze0 t k = k t := by
  cases t <;> rfl
def runWithStCands {α : Type} (mask : Word) (nstock : List Word) (cands : List Bound)
    (nsPow fuel count pw fw fpk : Nat) (body : List Word → Array Bound → (Nat → Option RowState) → α) : α :=
  zaa nstock (fun fn =>
    z93 cands (fun fc =>
      ze0 (buildStRangeK mask fn nsPow fuel pw fw 16 count 0 fpk .leaf id) (fun stT =>
        body fn (Array.mk fc) (btreeGet stT))))
theorem runWithStCands_eq {α : Type} (mask : Word) (nstock : List Word) (cands : List Bound)
    (nsPow fuel count pw fw fpk : Nat) (body : List Word → Array Bound → (Nat → Option RowState) → α) :
    runWithStCands mask nstock cands nsPow fuel count pw fw fpk body =
      body nstock cands.toArray (btreeGet (buildStRangeK mask nstock nsPow fuel pw fw 16 count 0 fpk .leaf id)) := by
  unfold runWithStCands
  rw [z79, z5a, z9f]
def zc (mask goal : Word) (entry : DagMoveRecord 256) : Bool :=
  let (move, select, inverse) := entry
  Nat.beq (mask &&& fullMask 256) mask &&
  Nat.beq (goal &&& mask) goal &&
  Nat.beq (zef move mask) mask &&
  Nat.beq (zef move goal) goal &&
  treeBlock 0 256 (fun k =>
    dagForceWord k (fun fk =>
      let i : Fin 256 := Fin.ofNat 256 fk
      Nat.beq (inverse (select i)).val fk &&
      Nat.beq (select (inverse i)).val fk &&
      (!mask.testBit fk || Nat.beq (zef move (Nat.shiftLeft 1 fk)) (Nat.shiftLeft 1 (inverse i).val))))
theorem zf {mask goal : Word} {entry : DagMoveRecord 256}
    (ok : zc mask goal entry = true) : z21 (width := 256) mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  simp only [zc, Bool.and_eq_true, Nat.beq_eq] at ok
  rcases ok with ⟨⟨⟨⟨hm, hg⟩, mm⟩, mg⟩, hall⟩
  have atI (i : Fin 256) :
      (inverse (select i)).val = i.val ∧
      (select (inverse i)).val = i.val ∧
      ((!mask.testBit i.val || Nat.beq (zef move (Nat.shiftLeft 1 i.val)) (Nat.shiftLeft 1 (inverse i).val)) = true) := by
    have hi := treeBlock_at hall (Nat.zero_le i.val) (by omega)
    simp only [z55] at hi
    have hfin : (Fin.ofNat 256 i.val : Fin 256) = i := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    rw [hfin] at hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  refine ⟨?_, ?_, hm, hg, ?_, mm, mg⟩
  · intro i; exact Fin.ext (atI i).1
  · intro i; exact Fin.ext (atI i).2.1
  · intro i hbit
    have h3 := (atI i).2.2
    simp only [hbit, Bool.not_true, Bool.false_or, Nat.beq_eq] at h3
    simpa [Nat.shiftLeft_eq] using h3
theorem dagMovesOfFastCheck {mask goal : Word} {cert : List (DagMoveRecord 256)}
    (ok : cert.all (zc mask goal) = true) :
    DagMovesOK mask goal 256 (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      zf (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, z3c left right bm gm basis mm mg⟩
end PEqualNP.Outside.L_meta_116645.Contraction
namespace PEqualNP.Outside.L_meta_116645.Cert
open PEqualNP.Outside.L_meta_116645.Contraction
def f0 : WordMoveStep := ([(0x5555555555555555555555555555555555555555555555555555555555555555,0)],[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,1)])
def f1 : WordMoveStep := ([(0x3333333333333333333333333333333333333333333333333333333333333333,0)],[(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,2)])
def f2 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0)],[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4)])
def f3 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff,0)],[(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,8)])
def f4 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff,0)],[(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,16)])
def f5 : WordMoveStep := ([(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,0)],[(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,32)])
def f6 : WordMoveStep := ([(0xffffffffffffffff0000000000000000ffffffffffffffff,0)],[(0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,64)])
def f7 : WordMoveStep := ([(0xffffffffffffffffffffffffffffffff,0)],[(0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,128)])
def s01 : WordMoveStep := ([(0x9999999999999999999999999999999999999999999999999999999999999999,0),(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0x4444444444444444444444444444444444444444444444444444444444444444,1)])
def s02 : WordMoveStep := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5,0),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0x5050505050505050505050505050505050505050505050505050505050505050,3)])
def s03 : WordMoveStep := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55,0),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)],[(0x5500550055005500550055005500550055005500550055005500550055005500,7)])
def s04 : WordMoveStep := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555,0),(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa,15)],[(0x5555000055550000555500005555000055550000555500005555000055550000,15)])
def s05 : WordMoveStep := ([(0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555,0),(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa,31)],[(0x5555555500000000555555550000000055555555000000005555555500000000,31)])
def s06 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555,0),(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa,63)],[(0x5555555555555555000000000000000055555555555555550000000000000000,63)])
def s07 : WordMoveStep := ([(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555,0),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,127)],[(0x5555555555555555555555555555555500000000000000000000000000000000,127)])
def s12 : WordMoveStep := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3,0),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)],[(0x3030303030303030303030303030303030303030303030303030303030303030,2)])
def s13 : WordMoveStep := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33,0),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)],[(0x3300330033003300330033003300330033003300330033003300330033003300,6)])
def s14 : WordMoveStep := ([(0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333,0),(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc,14)],[(0x3333000033330000333300003333000033330000333300003333000033330000,14)])
def s15 : WordMoveStep := ([(0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333,0),(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc,30)],[(0x3333333300000000333333330000000033333333000000003333333300000000,30)])
def s16 : WordMoveStep := ([(0xcccccccccccccccc3333333333333333cccccccccccccccc3333333333333333,0),(0xcccccccccccccccc0000000000000000cccccccccccccccc,62)],[(0x3333333333333333000000000000000033333333333333330000000000000000,62)])
def s17 : WordMoveStep := ([(0xcccccccccccccccccccccccccccccccc33333333333333333333333333333333,0),(0xcccccccccccccccccccccccccccccccc,126)],[(0x3333333333333333333333333333333300000000000000000000000000000000,126)])
def s23 : WordMoveStep := ([(0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f,0),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)],[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00,4)])
def s24 : WordMoveStep := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f,0),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)],[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000,12)])
def s25 : WordMoveStep := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f,0),(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0,28)],[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000,28)])
def s26 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f,0),(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0,60)],[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000,60)])
def s27 : WordMoveStep := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,124)],[(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000,124)])
def s34 : WordMoveStep := ([(0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff,0),(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000,8)])
def s35 : WordMoveStep := ([(0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff,0),(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00,24)],[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000,24)])
def s36 : WordMoveStep := ([(0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff,0),(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00,56)],[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000,56)])
def s37 : WordMoveStep := ([(0xff00ff00ff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff,0),(0xff00ff00ff00ff00ff00ff00ff00ff00,120)],[(0xff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000000000,120)])
def s45 : WordMoveStep := ([(0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff,0),(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16)],[(0xffff000000000000ffff000000000000ffff000000000000ffff00000000,16)])
def s46 : WordMoveStep := ([(0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff,0),(0xffff0000ffff00000000000000000000ffff0000ffff0000,48)],[(0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000,48)])
def s47 : WordMoveStep := ([(0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff,0),(0xffff0000ffff0000ffff0000ffff0000,112)],[(0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000,112)])
def s56 : WordMoveStep := ([(0xffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff,0),(0xffffffff000000000000000000000000ffffffff00000000,32)],[(0xffffffff000000000000000000000000ffffffff0000000000000000,32)])
def s57 : WordMoveStep := ([(0xffffffff00000000ffffffff0000000000000000ffffffff00000000ffffffff,0),(0xffffffff00000000ffffffff00000000,96)],[(0xffffffff00000000ffffffff00000000000000000000000000000000,96)])
def s67 : WordMoveStep := ([(0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff,0),(0xffffffffffffffff0000000000000000,64)],[(0xffffffffffffffff00000000000000000000000000000000,64)])
def qBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def qGoal : Word := 0xfffffffffffffffffffffffffffffffefffffffffffffffefffefffefffeeca0
def r6 (x : Word) : Word := x * 0x1000000000000000100000000000000010000000000000001
def r8 (x : Word) : Word := x * 0x100000000000000000000000000000001
def tM (s m n : Nat) (f : Nat → Bool) := @treeBlock_merge s m n f
abbrev tB := @treeBlock
abbrev Rk (s l : Nat) (f : Nat → Bool) : Prop := treeBlock s l f = true
abbrev dM := @dagMovesOfFastCheck
abbrev MvOK (m g : Word) (mv : Array WordMove) : Prop := DagMovesOK m g 256 mv
def pS (m : Word) (ix : List Nat) : List Word := projectDAGStock m qBase ix
def sF (m g : Word) (ix : List Nat) (l : Nat) : Bound := (m, pS m ix, l, g &&& m)
abbrev Bnd (b : Bound) : Prop := BinLower b.1 b.2.1 b.2.2.2 b.2.2.1
theorem dSB {b : Bound} {om og : Word} {o : List Word} (mv : WordMove) (h : BinLower om o og b.2.2.1) (ok : dagShiftCheckBin 256 b.1 b.2.2.2 om og b.2.1 o mv = true := by decide +kernel) : Bnd b := dagShiftLowerBin (width := 256) mv h ok
theorem nilK : KnownBin [] := fun _ h => False.elim (List.not_mem_nil h)
theorem eK {b : Bound} {bs : List Bound} (nw : Bnd b) (old : KnownBin bs) : KnownBin (b :: bs) := extendKnownBin old nw
def bsh (r i j : Nat) : Nat := Nat.shiftLeft (Nat.land (Nat.shiftRight r i) 1) j
def pX (p : Nat) (i : Fin 256) : Fin 256 := Fin.ofNat 256 (Nat.lor (Nat.lor (Nat.lor (bsh i.val 0 (p &&& 7)) (bsh i.val 1 ((p >>> 3) &&& 7))) (Nat.lor (bsh i.val 2 ((p >>> 6) &&& 7)) (bsh i.val 3 ((p >>> 9) &&& 7)))) (Nat.lor (Nat.lor (bsh i.val 4 ((p >>> 12) &&& 7)) (bsh i.val 5 ((p >>> 15) &&& 7))) (Nat.lor (bsh i.val 6 ((p >>> 18) &&& 7)) (bsh i.val 7 ((p >>> 21) &&& 7)))))
def M_3 := fullMask 8
def W_3 := pS M_3 [0,1,2]
def N_3 := normStock M_3 W_3
def M_4 := fullMask 16
def W_4 := pS M_4 [0,1,2,3]
def N_4 := normStock M_4 W_4
def M_5 := fullMask 32
def W_5 := pS M_5 [0,1,2,3,4]
def N_5 := normStock M_5 W_5
def M_6 := fullMask 64
def W_6 := pS M_6 [0,1,2,3,4,5]
def N_6 := normStock M_6 W_6
def M_7 := fullMask 128
def W_7 := pS M_7 [0,1,2,3,4,5,6]
def N_7 := normStock M_7 W_7
def M_8 := fullMask 256
def W_8 := pS M_8 [0,1,2,3,4,5,6,7]
def N_8 := normStock M_8 W_8
def unpP (k : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, pk => (pk &&& fullMask k, (pk >>> k) &&& fullMask k) :: unpP k n (pk >>> (2 * k))
def palB (cands : Array Bound) (np pi pd pb iw sb cb i : Nat) : List Bound := dagNodeBounds cands pi pd iw sb cb (unpack np pb i)
theorem nbMem {c : List Bound} {np pi pd pb iw sb cb : Nat} : ∀ i b, b ∈ palB c.toArray np pi pd pb iw sb cb i → b ∈ c := fun _ b hb => dagNodeBounds_mem b hb
def expTok (c : Nat) : Nat := (c >>> 8) * 1024 + (c &&& 255)
def treeLStr (pw fw : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | n + 1, j, cur => dagForceWord (expTok ((cur &&& fullMask fw) >>> pw)) (fun tk => dagForceWord (cur >>> fw) (fun nxt => (tk, j, 0) :: treeLStr pw fw n (j + 1) nxt))
def unpXStr (w tb db tm dm : Nat) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, cur => let c := cur &&& fullMask w; dagForceWord (expTok (c &&& tm)) (fun tk => dagForceWord (cur >>> w) (fun nxt => (tk, (c >>> tb) &&& dm, c >>> (tb + db)) :: unpXStr w tb db tm dm n nxt))
def extLB (pw fw fpk tix xix xd tiw tsb xiw xsb tb db ab : Nat) : DagLinkList :=
  fun p =>
    let te := unpack tix tiw p
    let xe := unpack xix xiw p
    let toff := te >>> tsb
    let tsz := te &&& fullMask tsb
    let xsz := xe &&& fullMask xsb
    let xw := tb + db + ab
    dagForceWord ((fpk >>> (fw * toff)) &&& fullMask (fw * tsz)) (fun fcur => dagForceWord ((xd >>> (xw * (xe >>> xsb))) &&& fullMask (xw * xsz)) (fun xcur => treeLStr pw fw tsz toff fcur ++ unpXStr xw tb db (fullMask tb) (fullMask db) xsz xcur))
abbrev RootOK (np : Nat) (m g : Word) (nb : Nat → List Bound) (cnt : Nat) (st : Nat → Option RowState) (mv : Array WordMove) (l : DagLinkList) (e : List Witness) (n : List Word) (fl : Nat) : Prop :=
  dagCheckRootsFastBin m g (nb cnt) e cnt st mv l n np fl = true
def dagSideOK (np : Nat) (mask goal : Word) (stock : List Word) (ps : List (Nat × Nat)) (witnesses : List Witness) (bounds : List Bound) : Bool :=
  (np == 2 ^ (normStock mask stock).length) && (mask &&& fullMask 256 == mask) && (goal &&& mask == goal) && (goal != 0 && goal != mask) &&
  pairsValid mask goal ps && stock.all (fun w => w &&& mask == w) &&
  ((normStock mask stock).dedup.length == (normStock mask stock).length) &&
  witnesses.all (essentialB mask goal stock) && bounds.all (fun b => mask &&& b.1 == b.1)
def stOf (m : Word) (n : List Word) (np fl cnt pw fw fpk : Nat) : Nat → Option RowState := btreeGet (buildStRangeK m n np fl pw fw 16 cnt 0 fpk .leaf id)
theorem ofRR {m g : Word} {n : List Word} {c : List Bound} {np fl cnt pw fw fpk : Nat} (nf : Array Bound → Nat → List Bound) {mv : Array WordMove} {l : DagLinkList} {e : List Witness} (h : runWithStCands m n c np fl cnt pw fw fpk (fun fn cf st => dagCheckRootsFastBin m g (nf cf cnt) e cnt st mv l fn np fl) = true := by decide +kernel) : RootOK np m g (nf c.toArray) cnt (stOf m n np fl cnt pw fw fpk) mv l e n fl := by rw [runWithStCands_eq] at h; exact h
theorem ofRk {m g : Word} {p : List (Nat × Nat)} {n : List Word} {c : List Bound} {np fl cnt md pw fw fpk : Nat} (nf : Array Bound → Nat → List Bound) {mv : Array WordMove} {l : DagLinkList} (s ln : Nat) (h : runWithStCands m n c np fl cnt pw fw fpk (fun _ cf st => treeBlock s ln (dagCheckNodeFastBin m g p (nf cf) cnt md st mv l)) = true := by decide +kernel) : Rk s ln (dagCheckNodeFastBin m g p (nf c.toArray) cnt md (stOf m n np fl cnt pw fw fpk) mv l) := by rw [runWithStCands_eq] at h; exact h
theorem mkDagLower {np : Nat} {mask goal : Word} (ps : List (Nat × Nat)) (nodeBounds : Nat → List Bound) (microDepth : Nat) {fuel count : Nat} {stock : List Word} {states : Nat → Option RowState} {moves : Array WordMove} {linkList : DagLinkList}
    {bounds : List Bound} {witnesses : List Witness}
    (autos : DagMovesOK mask goal 256 moves) (known : KnownBin bounds)
    (nodeCheck : Rk 0 count (dagCheckNodeFastBin mask goal ps nodeBounds count microDepth states moves linkList))
    (rootCheck : RootOK np mask goal nodeBounds count states moves linkList witnesses (normStock mask stock) fuel)
    (nodeSub : ∀ i b, b ∈ nodeBounds i → b ∈ bounds)
    (side : dagSideOK np mask goal stock ps witnesses bounds = true := by decide +kernel) : BinLower mask stock goal (fuel + 1) := by
  simp only [dagSideOK, Bool.and_eq_true] at side
  rcases side with ⟨⟨⟨⟨⟨⟨⟨⟨hnp, hm⟩, hg⟩, hp1, hp2⟩, hs⟩, hst⟩, hnd⟩, hess⟩, hsub⟩
  unfold RootOK at rootCheck
  exact lowerDagFastBin (beq_iff_eq.mp hnp) (beq_iff_eq.mp hm) (beq_iff_eq.mp hg) ⟨bne_iff_ne.mp hp1, bne_iff_ne.mp hp2⟩ hs autos
    (stockMaskedOfCheck hst) (List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp hnd)) hess known
    (fun x hx => beq_iff_eq.mp (List.all_eq_true.mp hsub x hx)) nodeSub rootCheck nodeCheck
def U_0 : DagMoveRecord 256 := ([s01,s13,s23],pX 0xfac419,pX 0xfac2c2)
def U_1 : DagMoveRecord 256 := ([s01,s23],pX 0xfac4c1,pX 0xfac4c1)
def U_2 : DagMoveRecord 256 := ([s02,s13],pX 0xfac21a,pX 0xfac21a)
def U_3 : DagMoveRecord 256 := ([s12],pX 0xfac650,pX 0xfac650)
def U_4 : DagMoveRecord 256 := ([s02,s12,s23],pX 0xfac2c2,pX 0xfac419)
def U_5 : DagMoveRecord 256 := ([s03],pX 0xfac08b,pX 0xfac08b)
def U_6 : DagMoveRecord 256 := ([s01,s12],pX 0xfac611,pX 0xfac642)
def U_7 : DagMoveRecord 256 := ([s01,s23,s45],pX 0xfa54c1,pX 0xfa54c1)
def U_8 : DagMoveRecord 256 := ([s01],pX 0xfac681,pX 0xfac681)
def U_9 : DagMoveRecord 256 := ([s02,s12,s23,s45],pX 0xfa52c2,pX 0xfa5419)
def U_a : DagMoveRecord 256 := ([s03,s45],pX 0xfa508b,pX 0xfa508b)
def U_b : DagMoveRecord 256 := ([s12,s45],pX 0xfa5650,pX 0xfa5650)
def U_c : DagMoveRecord 256 := ([s13,s23],pX 0xfac458,pX 0xfac2d0)
def U_d : DagMoveRecord 256 := ([s23],pX 0xfac4c8,pX 0xfac4c8)
def U_e : DagMoveRecord 256 := ([s45],pX 0xfa5688,pX 0xfa5688)
def G_0 : Word := 0xe8
def F_0 : Bound := (M_3,W_3,4,G_0)
def E_0 := unpackWitnesses W_3 [1538,263681,526849]
def C_0 : List Bound := []
def P_0 := unpP 3 16 0x1ce5639d73c51835a694d2d3
def D_0 : Nat := 0xe
def L_0 := extLB 1 4 D_0 0x1 0x0 0x0 1 1 0 0 1 1 0
def S_0 := stOf M_3 N_3 8 3 1 1 4 D_0
def V_0 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_0 : MvOK M_3 G_0 V_0 := dM (by decide +kernel)
def Q_0 (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_0 := Q_0 C_0.toArray
def X_0 := dagCheckNodeFastBin M_3 G_0 P_0 J_0 1 0 S_0 V_0 L_0
theorem R_0 : RootOK 8 M_3 G_0 J_0 1 S_0 V_0 L_0 E_0 N_3 3 := ofRR Q_0
theorem Y_0 : Rk 0 1 X_0 := ofRk Q_0 0 1
theorem K_0 : KnownBin C_0 := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_0 : Bnd F_0 := mkDagLower P_0 J_0 0 A_0 K_0 Y_0 R_0 nbMem
def G_1 : Word := 0xfee8
def F_2 := sF 0xf0f G_1 [0,1,3] 4
theorem H_2 : Bnd F_2 := dSB [s23] H_0
def F_3 := sF 0x3333 G_1 [0,2,3] 4
theorem H_3 : Bnd F_3 := dSB [s12,s23] H_0
def F_4 := sF 0x5555 G_1 [1,2,3] 4
theorem H_4 : Bnd F_4 := dSB [s01,s12,s23] H_0
def F_1 : Bound := (M_4,W_4,7,G_1)
def E_1 := unpackWitnesses W_4 [1538,263681,526849,791041]
def C_1 : List Bound := [F_2,F_0,F_3,F_4]
def P_1 := unpP 4 50 0x8f4f2f0d1c0b1a4929071f160e852c254a8386438d4d8b8e2b4e091b472e0a271d17050c06034c8c8a892a26464519151323
def D_1 : Nat := 0x46144c69920f90648132078
def L_1 := extLB 3 13 D_1 0x320aaca1 0x2d140 0x16484323248a1231391085063372999948d88664423 5 2 6 3 10 3 4
def S_1 := stOf M_4 N_4 16 6 7 3 13 D_1
def V_1 := dagMoves ([U_d,U_3,U_c,U_8,U_1,U_6,U_0,U_2] : List (DagMoveRecord 256))
theorem A_1 : MvOK M_4 G_1 V_1 := dM (by decide +kernel)
def Q_1 (c : Array Bound) : Nat → List Bound := palB c 0x57 0x40 0xe4 1 4 3 2
def J_1 := Q_1 C_1.toArray
def X_1 := dagCheckNodeFastBin M_4 G_1 P_1 J_1 7 0 S_1 V_1 L_1
theorem R_1 : RootOK 16 M_4 G_1 J_1 7 S_1 V_1 L_1 E_1 N_4 6 := ofRR Q_1
theorem Y_1 : Rk 0 7 X_1 := ofRk Q_1 0 7
theorem K_1 : KnownBin C_1 := (eK H_2 (eK H_0 (eK H_3 (eK H_4 nilK))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1 : Bnd F_1 := mkDagLower P_1 J_1 0 A_1 K_1 Y_1 R_1 nbMem
def G_5 : Word := 0xfffefee8
def F_6 := sF 0xff00ff G_5 [0,1,2,4] 7
theorem H_6 : Bnd F_6 := dSB [s34] H_1
def F_7 := sF 0xf0f0f0f G_5 [0,1,3,4] 7
theorem H_7 : Bnd F_7 := dSB [s23,s34] H_1
def F_8 := sF 0x33333333 G_5 [0,2,3,4] 7
theorem H_8 : Bnd F_8 := dSB [s12,s23,s34] H_1
def F_9 := sF 0xf000f G_5 [0,1,4] 4
theorem H_9 : Bnd F_9 := dSB [s24,s34] H_0
def F_a := sF 0x55555555 G_5 [1,2,3,4] 7
theorem H_a : Bnd F_a := dSB [s01,s12,s23,s34] H_1
def F_b := sF 0x330033 G_5 [0,2,4] 4
theorem H_b : Bnd F_b := dSB [s12,s24,s34] H_0
def F_c := sF 0x3030303 G_5 [0,3,4] 4
theorem H_c : Bnd F_c := dSB [s13,s24] H_0
def F_d := sF 0x11111111 G_5 [2,3,4] 4
theorem H_d : Bnd F_d := dSB [s02,s13,s24,s34] H_0
def F_5 : Bound := (M_5,W_5,10,G_5)
def E_5 := unpackWitnesses W_5 [1538,263681,526849,791041,1057281]
def C_5 : List Bound := [F_0,F_6,F_7,F_8,F_1,F_2,F_9,F_a,F_b,F_c,F_d]
def P_5 := unpP 5 60 0x865198549586a1346853858112590d870332351c0490b1590e12c3523809270140ac871684e028470e42d09c050600c018034621885212844942310c429091484a11886214310a42508c43
def D_5 : Nat := 0x1a44a68112283d690d9a8358a0d12733060ca282a684a498284809ca8234a0800e1b0a868161903865a9176805da1966905629146bc51a9148a44d2f132a44ca0130bc4e28116a04628102a03c360e0583a290c4a431200c2bc30a90c2a02daf0a6a428290a0d82416092a4202f080ba202e080aa20290803a201c878a61921064601a298549c1421058a41129042a4102f040a41229832840c278309c0c21830840da182264081f02066081902026040f80
def L_5 := extLB 7 18 D_5 0x271000000000000269000000000000000984000000000000002599464990639000000000000000002318a621864000000084400002090000000000805f97a800769d1725b3634005e9715a55a001354a513408cf304ab24c6d0f81502401 0x1fa10000000000000fc0fd0800000000000000000000007c87d0bd88e34ef17704000db0ec0f5c3aa2d1200000000000000000000000cc2e41308d821be18000000000bd0800000176200000000016c5b220002c4348d995c3c9f92f827b0bc0ddc2ea2731390595ac055d1ad0d5c6a2639c153c9883e716484b4012000 0x27140126b40066a40026940a6005c8233409e3250620a303229408a2850824b4e8233427e4a4e7e32426e494e6e314266484e663042722a50222a40620a306e29501e29405e09306628501628405a08301202344a59500659404658500258404a515046505012023802525c0249507e21400241307e21409a205006394e7e214202384e7a20420a3350121b40023250061a408a0850522b500a2b40061a4046195006224e061a4202214e02194246104e4608420a22304e1b500a1b40461a500a12502a0c500a0b50a6005c41f84c11f83c05f82c01f81ca6005c42004c12003c06002c05f03c75e36025e35081534069e26019e2507d524001d2309149603149505cf94089486029485058f84019e4527daa5e7d52523582312142306da95e6d51521d814131414065985e65485271924e717a4371424221923e217a332142326d914e6d79436d41421d913e1d79331d413265904e65784365404215903e15783315403245c26c01c25c01b24c49a96005a9507d394045a86001a85079384049a15245a05279385205835001825001715001685c11014c41005c056a5041005005583c555360115350113340495260055250053240455160015150013140a4f86040f85001184c00d040094b5209434045105e44f85201284d112b50052a5040c85040cb4d11125205115240c95c11004c05003c40fc5210fb5204fa5240c84d10c83d04c82d84bd6280bc6280a36e80636268ba622cb2500cb2403c8a32205a3064b96228b15008b1403889321c593064a06e64606214885140585000884110584038c03e3868320068310038304cb35208b34244b2526c915e6c81536c59521c914e1c81431c594264905e64805364585214904e148043145842449a5e489152049142449052448c6248836204835244826244796244706e446862545b52105b42485a52045a4244595244505f44485e444053443852583453443353682a52182a42042a3264295214294264205e64185364105214204e141843141042a00b43940a43380a338c09432c09330c0923880843280833080823 10 3 13 5 11 7 6
def S_5 := stOf M_5 N_5 32 9 79 7 18 D_5
def V_5 := dagMoves ([([s34],pX 0xfab888,pX 0xfab888),U_d,([s24,s34],pX 0xfab508,pX 0xfaa8c8),([s23,s34],pX 0xfaa8c8,pX 0xfab508),U_3,([s12,s34],pX 0xfab850,pX 0xfab850),U_c,([s14,s24,s34],pX 0xfab460,pX 0xfa98d0),([s13,s23,s34],pX 0xfaa858,pX 0xfab310),([s12,s23],pX 0xfac2d0,pX 0xfac458),([s12,s24,s34],pX 0xfab310,pX 0xfaa858),([s13],pX 0xfac298,pX 0xfac298),([s14,s34],pX 0xfab2a0,pX 0xfa9898),([s13,s24],pX 0xfaa318,pX 0xfaa318),([s14,s23,s34],pX 0xfaa2e0,pX 0xfa9518),([s12,s23,s34],pX 0xfa98d0,pX 0xfab460),U_8,([s01,s34],pX 0xfab881,pX 0xfab881),U_1,([s01,s24,s34],pX 0xfab501,pX 0xfaa8c1),([s01,s23,s34],pX 0xfaa8c1,pX 0xfab501),([s02,s12],pX 0xfac642,pX 0xfac611),([s03,s13,s23],pX 0xfac443,pX 0xfac0d1),([s04,s14,s24,s34],pX 0xfab444,pX 0xfa88d1),U_6,([s01,s12,s34],pX 0xfab811,pX 0xfab842),U_0,([s01,s14,s24,s34],pX 0xfab421,pX 0xfa98c2),([s01,s13,s23,s34],pX 0xfaa819,pX 0xfab302),U_2,([s02,s14,s34],pX 0xfab222,pX 0xfa981a),([s03,s14,s23,s34],pX 0xfaa223,pX 0xfa911a),([s03,s14,s23],pX 0xfa9423,pX 0xfa90e2),([s01,s12,s23],pX 0xfac0d1,pX 0xfac443),([s01,s12,s24,s34],pX 0xfab111,pX 0xfaa843),([s01,s13],pX 0xfac099,pX 0xfac283),([s01,s13,s24],pX 0xfaa119,pX 0xfaa303),([s02,s13,s23],pX 0xfac05a,pX 0xfac213),([s02,s14,s24,s34],pX 0xfab062,pX 0xfa9813),([s02,s13,s24,s34],pX 0xfa911a,pX 0xfaa223),([s01,s12,s23,s34],pX 0xfa88d1,pX 0xfab444)] : List (DagMoveRecord 256))
theorem A_5 : MvOK M_5 G_5 V_5 := dM (by decide +kernel)
def Q_5 (c : Array Bound) : Nat → List Bound := palB c 0xb00ba00900a0a009a0960a00990809689a98060a9aaa08a0a0008a5727486686a7664a43542144 0x804e99a32e650c898e31661ee21c04000 0x60063971a39850a19230a853206521037350210732419704321165732065073421 4 11 4 4
def J_5 := Q_5 C_5.toArray
def X_5 := dagCheckNodeFastBin M_5 G_5 P_5 J_5 79 0 S_5 V_5 L_5
theorem R_5 : RootOK 32 M_5 G_5 J_5 79 S_5 V_5 L_5 E_5 N_5 9 := ofRR Q_5
theorem Y_5 : Rk 0 79 X_5 := ofRk Q_5 0 79
theorem K_5 : KnownBin C_5 := (eK H_0 (eK H_6 (eK H_7 (eK H_8 (eK H_1 (eK H_2 (eK H_9 (eK H_a (eK H_b (eK H_c (eK H_d nilK)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_5 : Bnd F_5 := mkDagLower P_5 J_5 0 A_5 K_5 Y_5 R_5 nbMem
def G_e : Word := 0xd4
def F_e : Bound := (M_3,W_3,4,G_e)
def E_e := unpackWitnesses W_3 [1027,263168,526336]
def C_e : List Bound := []
def P_e := unpP 3 16 0x1ce72ab9e3cc18a7efb0409a
def D_e : Nat := 0xe
def L_e := extLB 1 4 D_e 0x1 0x0 0x0 1 1 0 0 1 1 0
def S_e := stOf M_3 N_3 8 3 1 1 4 D_e
def V_e := dagMoves ([] : List (DagMoveRecord 256))
theorem A_e : MvOK M_3 G_e V_e := dM (by decide +kernel)
def Q_e (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_e := Q_e C_e.toArray
def X_e := dagCheckNodeFastBin M_3 G_e P_e J_e 1 0 S_e V_e L_e
theorem R_e : RootOK 8 M_3 G_e J_e 1 S_e V_e L_e E_e N_3 3 := ofRR Q_e
theorem Y_e : Rk 0 1 X_e := ofRk Q_e 0 1
theorem K_e : KnownBin C_e := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_e : Bnd F_e := mkDagLower P_e J_e 0 A_e K_e Y_e R_e nbMem
def G_f : Word := 0xfffeeac0
def F_g := sF 0x550055 G_f [1,2,4] 4
theorem H_g : Bnd F_g := dSB [s01,s12,s24,s34] H_0
def F_h := sF 0x555500 G_f [1,2,3] 4
theorem H_h : Bnd F_h := dSB [f4,s03] H_e
def F_i := sF 0xa500a5 G_f [0,1,4] 4
theorem H_i : Bnd F_i := dSB [f2,s24,s34] H_0
def F_j := sF 0xc030c03 G_f [0,1,4] 4
theorem H_j : Bnd F_j := dSB [f3,s24,s34] H_0
def F_f : Bound := (M_5,W_5,8,G_f)
def E_f := unpackWitnesses W_5 [4616,265220,527362,791041,1057281]
def C_f : List Bound := [F_g,F_c,F_h,F_i,F_j]
def P_f := unpP 5 60 0x234561c50b2f4352bc4b27014439891ecb1239491686f0ac090e44e1a4870602d09c47650a9618a654946018666715a460b52521885212844732b54e6398d1486b19ca752c310a44621909
def D_f : Nat := 0x932419405513e34c8e32217083e248c41f104c41f0
def L_f := extLB 4 14 D_f 0xb400000267931c1 0xd3b2920900 0x4c1886084383a614e2ea116908a09d4f438721934cf109f8443641fb10cd105e8423 6 2 8 4 10 4 3
def S_f := stOf M_5 N_5 32 7 12 4 14 D_f
def V_f := dagMoves ([U_3,U_1,U_4,U_0,U_2,U_5] : List (DagMoveRecord 256))
theorem A_f : MvOK M_5 G_f V_f := dM (by decide +kernel)
def Q_f (c : Array Bound) : Nat → List Bound := palB c 0x34f 0x50 0x28c8 1 4 3 3
def J_f := Q_f C_f.toArray
def X_f := dagCheckNodeFastBin M_5 G_f P_f J_f 12 0 S_f V_f L_f
theorem R_f : RootOK 32 M_5 G_f J_f 12 S_f V_f L_f E_f N_5 7 := ofRR Q_f
theorem Y_f : Rk 0 12 X_f := ofRk Q_f 0 12
theorem K_f : KnownBin C_f := (eK H_g (eK H_c (eK H_h (eK H_i (eK H_j nilK)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_f : Bnd F_f := mkDagLower P_f J_f 0 A_f K_f Y_f R_f nbMem
def G_k : Word := 0xfffffffefffeeac0
def F_l := sF 0x55005500550055 G_k [1,2,4,5] 7
theorem H_l : Bnd F_l := dSB [s01,s12,s24,s35] H_1
def F_m := sF 0x303030303030303 G_k [0,3,4,5] 7
theorem H_m : Bnd F_m := dSB [s13,s24,s35,s45] H_1
def F_n := sF 0xffff0000ffff G_k [0,1,2,3,5] 8
theorem H_n : Bnd F_n := dSB [s45] H_f
def F_o := sF 0x5500005500 G_k [1,2,3] 4
theorem H_o : Bnd F_o := dSB [f5,s03] H_e
def F_p := sF 0x5500000055 G_k [1,2,5] 4
theorem H_p : Bnd F_p := dSB [s01,s12,s25,s35,s45] H_0
def F_q := sF 0x3000300030003 G_k [0,4,5] 4
theorem H_q : Bnd F_q := dSB [s14,s25,s34,s45] H_0
def F_r := sF 0xa500a500a500a5 G_k [0,1,4,5] 7
theorem H_r : Bnd F_r := dSB [f2,s24,s35] H_1
def F_s := sF 0xc030c030c030c03 G_k [0,1,4,5] 7
theorem H_s : Bnd F_s := dSB [f3,s24,s35] H_1
def F_t := sF 0x30300000303 G_k [0,3,5] 4
theorem H_t : Bnd F_t := dSB [s13,s25,s45] H_0
def F_u := sF 0x30300003030 G_k [0,2,3] 4
theorem H_u : Bnd F_u := dSB [f5,s02,s12,s23] H_e
def F_v := sF 0x3033030 G_k [0,2,3] 4
theorem H_v : Bnd F_v := dSB [f4,s02,s12,s23] H_e
def F_k : Bound := (M_6,W_6,11,G_k)
def E_k := unpackWitnesses W_6 [4616,265220,527362,791041,1057281,1327617]
def C_k : List Bound := [F_l,F_g,F_m,F_f,F_n,F_o,F_p,F_q,F_c,F_r,F_h,F_s,F_t,F_u,F_v]
def P_k := unpP 6 60 0x4b0090f305908e0c91070b201804d0470870713141493061460302922860060c643083032c31c2aa29a2282181651558288248228211241144184144124110e30d314d28e30e30d0a20920cb0c714728b061051049086106209
def D_k : Nat := 0x1ae6d06b91ae5f681741e572895920530b945ae492510da13a6a0e5a738684e11837498d83633098cc1e33464c81ab2680c4902f460ba362d4a0ada72a684a9212a8d8a1aea76b89d262647a94a2248a08da8238a084a11f09c7c211f0d874161d68469a9996a0603e180b859a7156845417144624c17134724919928a0449c8f2423d188d05c35a10c29c32290b0f82c2f0b0982c990a07c281c8a06a28190a68425210946024a70928425af086a420a908280202f0849e1d27074861d21078a41929062bc18a9060fa183e060bc18290609a19a1050da14360509e142705084141e850521011846840d21834620c27030860c210305c0c118368608990207e081f02066081902466041181026041f80
def L_k := extLB 7 18 D_k 0x3c0800000000000000000000077100000000000ec2003a880000000000000e83cc400000e4200388800000000000000000038080000000000000de20000000000000000000001b8768eb2d43a4400000cc790b18800c4384700800be370c005b1b25606b8d61a8400298800a060027100000134660ca20012463946188508a088007e4001e93b26e8c956aa854886e4a392215011809801 0x3c85e210000003b860000007684001d810000000000000ea10003a420000000000000000000000000000000000000000000007407984000e50f204001c61e208000000000df1ef07743b62d916c04001a27cf165931c976c0005d06d89606ae1558ea454e2a60d20a8c33e49e0ce0a68400095280024c4000901c68e30316100045062050c28223e19e08de96e08001ac6d226712c3d3d286c3e29a28c084e92038558014000 0xee901398400ea0f47b2300ec4c0380300ea9003823c1e6900399400e41b0351305de94077a400ca4c0319300c4080309300dc1f03685c0d6130b73520d6d00b635e2d6d4972a501ca90134a5c5c8940722404c8540321404ac1402b0400cc0f13407c4ce17031a401c28c12a8410ba0f470a304c25016e04d0b80f4f124e3c29087123e1c28c8b114e2c25083113e0c24c9af84f6a810d2f83f4a80cd30a401bc8c02f1304b0170240305ba9406ea404ba5402e94048e140238404bad406e2402bcd78aeb522b89482c3484b09712ba500908f12bb4d4aed7023b4c4ae9346ab500aa9402995008e5302907c08ed002887c4a05b02807c3a4948692422a4548a885e2a01492787c19c0f02686d0961342383d29ad48a505e094138a645308ed012486c290d78a3b5258690461a315849446124106c488190220829045f2310624881e02e07408c0d02217c9001813047c1400a82037e978df25217e9385f24205e4c09f85e27c1481f84e07c1081701247c9041692202a0889e3522765789d4622701b958a501629005b23215a8c118950062500169304461450d0500461040d0400560f41203c0380c40a830262d489825225c5789695265417d9105345413d110430520f49636e256d880db4d35498855252152900951622501b9908624421480d84102810093a5f24c97892a532489480a23d247188d1362144d48912622425b8901620365340a14c23a1b88e062234d488b85f22c1788a852522504489311264a449123118485088410220c40602101204c88b5222094c0412221c178868532181480202291358e04c63212d4ec4262710949442421108ca8416261054904142a0e1be8306ea0a18e8206260e17d8305e60a14d8205240e13d0304e40a10d0204290714e01b5320690ec115370450d4113310448e8105360410d01033 11 4 13 5 11 7 4
def S_k := stOf M_6 N_6 64 10 121 7 18 D_k
def V_k := dagMoves ([U_e,U_3,U_b,U_1,U_7,U_4,U_9,U_0,U_2,U_5,U_a] : List (DagMoveRecord 256))
theorem A_k : MvOK M_6 G_k V_k := dM (by decide +kernel)
def Q_k (c : Array Bound) : Nat → List Bound := palB c 0xb8000bc80f04800955e0782978526fabe5203ecf7de727d40f7c9e07800f7d2d54d0d43a1099d25192a3663d2b2c10f4d64f79de73baf391e2939d089b9124a923155a1ab52839ce449ce7 0x8858357e57867266d56856265d55765164b64563f63963362d62671f7187108088008000 0x71b900a5432a814a2c61741d5203615053ed24c7120c83204d2106687215b937c1e5c120834107714302351240614230c1432073a561206154320ec514320a563204187154320 5 12 4 4
def J_k := Q_k C_k.toArray
def X_k := dagCheckNodeFastBin M_6 G_k P_k J_k 121 0 S_k V_k L_k
theorem R_k : RootOK 64 M_6 G_k J_k 121 S_k V_k L_k E_k N_6 10 := ofRR Q_k
theorem T_k_0 : Rk 0 96 X_k := ofRk Q_k 0 96
theorem T_k_1 : Rk 96 25 X_k := ofRk Q_k 96 25
theorem Y_k : Rk 0 121 X_k := (tM 0 96 25 X_k T_k_0 T_k_1)
theorem K_k : KnownBin C_k := (eK H_l (eK H_g (eK H_m (eK H_f (eK H_n (eK H_o (eK H_p (eK H_q (eK H_c (eK H_r (eK H_h (eK H_s (eK H_t (eK H_u (eK H_v nilK)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_k : Bnd F_k := mkDagLower P_k J_k 0 A_k K_k Y_k R_k nbMem
def G_w : Word := 0xffd4
def F_w : Bound := (M_4,W_4,5,G_w)
def E_w := unpackWitnesses W_4 [1027,263168,526336,790528]
def C_w : List Bound := [F_e]
def P_w := unpP 4 44 0x5e3e0d1c0b1a58381f070e163d345b525c3a5f091b183f0a561d39360c17145906125d3b1937575408040232
def D_w : Nat := 0x0
def L_w := extLB 1 2 D_w 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_w := stOf M_4 N_4 16 4 0 1 2 D_w
def V_w := dagMoves ([] : List (DagMoveRecord 256))
theorem A_w : MvOK M_4 G_w V_w := dM (by decide +kernel)
def Q_w (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_w := Q_w C_w.toArray
def X_w := dagCheckNodeFastBin M_4 G_w P_w J_w 0 0 S_w V_w L_w
theorem R_w : RootOK 16 M_4 G_w J_w 0 S_w V_w L_w E_w N_4 4 := ofRR Q_w
theorem Y_w : Rk 0 0 X_w := rfl
theorem K_w : KnownBin C_w := (eK H_e nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_w : Bnd F_w := mkDagLower P_w J_w 0 A_w K_w Y_w R_w nbMem
def G_x : Word := 0xfee0
def F_x : Bound := (M_4,W_4,5,G_x)
def E_x := unpackWitnesses W_4 [2564,265220,526849,791041]
def C_x : List Bound := [F_4]
def P_x := unpP 4 54 0x8f4f2f3e0d1c0b1a1f490e293d072c164a8586258d4d8e8b4e2b1b3a0a093f39472e17271d06360c35054c8c3b372a268a8919154645
def D_x : Nat := 0x0
def L_x := extLB 1 2 D_x 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_x := stOf M_4 N_4 16 4 0 1 2 D_x
def V_x := dagMoves ([] : List (DagMoveRecord 256))
theorem A_x : MvOK M_4 G_x V_x := dM (by decide +kernel)
def Q_x (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_x := Q_x C_x.toArray
def X_x := dagCheckNodeFastBin M_4 G_x P_x J_x 0 0 S_x V_x L_x
theorem R_x : RootOK 16 M_4 G_x J_x 0 S_x V_x L_x E_x N_4 4 := ofRR Q_x
theorem Y_x : Rk 0 0 X_x := rfl
theorem K_x : KnownBin C_x := (eK H_4 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_x : Bnd F_x := mkDagLower P_x J_x 0 A_x K_x Y_x R_x nbMem
def G_y : Word := 0xfffffffffffffffefffffffefffeeac0
def F_z := sF 0x550055005500550055005500550055 G_y [1,2,4,5,6] 10
theorem H_z : Bnd F_z := dSB [s01,s12,s24,s35,s46,s56] H_5
def F_10 := sF 0x3030303030303030303030303030303 G_y [0,3,4,5,6] 10
theorem H_10 : Bnd F_10 := dSB [s13,s24,s35,s46] H_5
def F_11 := sF 0x50005000500050005000500050005 G_y [1,4,5,6] 7
theorem H_11 : Bnd F_11 := dSB [s01,s14,s25,s36] H_1
def F_12 := sF 0x30003000300030003000300030003 G_y [0,4,5,6] 7
theorem H_12 : Bnd F_12 := dSB [s14,s25,s36] H_1
def F_13 := sF 0x5500550000000000550055 G_y [1,2,4,6] 7
theorem H_13 : Bnd F_13 := dSB [s01,s12,s24,s36,s56] H_1
def F_14 := sF 0xffffffff00000000ffffffff G_y [0,1,2,3,4,6] 11
theorem H_14 : Bnd F_14 := dSB [s56] H_k
def F_15 := sF 0xffff0000ffff0000ffff0000ffff G_y [0,1,2,3,5,6] 11
theorem H_15 : Bnd F_15 := dSB [s45,s56] H_k
def F_16 := sF 0x55000000550000005500000055 G_y [1,2,5,6] 7
theorem H_16 : Bnd F_16 := dSB [s01,s12,s25,s36,s45,s56] H_1
def F_17 := sF 0x30303030000000003030303 G_y [0,3,4,6] 7
theorem H_17 : Bnd F_17 := dSB [s13,s24,s36,s46,s56] H_1
def F_18 := sF 0x303000003030000030300000303 G_y [0,3,5,6] 7
theorem H_18 : Bnd F_18 := dSB [s13,s25,s36,s46] H_1
def F_19 := sF 0xff000000000000ff00 G_y [0,1,2,3] 5
theorem H_19 : Bnd F_19 := dSB [f6,s03] H_w
def F_1a := sF 0xffff000000000000ffff G_y [0,1,2,3,6] 8
theorem H_1a : Bnd F_1a := dSB [s46,s56] H_f
def F_1b := sF 0xa500a500a500a500a500a500a500a5 G_y [0,1,4,5,6] 10
theorem H_1b : Bnd F_1b := dSB [f2,s24,s35,s46,s56] H_5
def F_1c := sF 0xc030c030c030c030c030c030c030c03 G_y [0,1,4,5,6] 10
theorem H_1c : Bnd F_1c := dSB [f3,s24,s35,s46,s56] H_5
def F_1d := sF 0x55000000550000550000005500 G_y [1,2,3,5] 5
theorem H_1d : Bnd F_1d := dSB [f6,s03,s35,s45] H_w
def F_1e := sF 0x500050000000000050005 G_y [1,4,6] 4
theorem H_1e : Bnd F_1e := dSB [s01,s14,s26,s34,s46,s56] H_0
def F_1f := sF 0xffff00 G_y [0,1,2,3] 5
theorem H_1f : Bnd F_1f := dSB [f4,s03] H_w
def F_1g := sF 0x550000000000000055 G_y [1,2,6] 4
theorem H_1g : Bnd F_1g := dSB [s01,s12,s26,s36,s46,s56] H_0
def F_1h := sF 0xff0000ff00 G_y [0,1,2,3] 5
theorem H_1h : Bnd F_1h := dSB [f5,s03] H_w
def F_1i := sF 0xf0f000000000000f0f0 G_y [0,1,2,3] 5
theorem H_1i : Bnd F_1i := dSB [f6,s02,s12,s23] H_w
def F_1j := sF 0xf0ff0f0 G_y [0,1,2,3] 5
theorem H_1j : Bnd F_1j := dSB [f4,s02,s12,s23] H_w
def F_1k := sF 0x3000000030000000300000003 G_y [0,5,6] 4
theorem H_1k : Bnd F_1k := dSB [s15,s26,s35,s46] H_0
def F_1l := sF 0xf0f0000f0f0 G_y [0,1,2,3] 5
theorem H_1l : Bnd F_1l := dSB [f5,s02,s12,s23] H_w
def F_1m := sF 0x55550000555500 G_y [1,2,3,5] 5
theorem H_1m : Bnd F_1m := dSB [f4,s03,s35,s45] H_w
def F_1n := sF 0x3030000000000000303 G_y [0,3,6] 4
theorem H_1n : Bnd F_1n := dSB [s13,s26,s46,s56] H_0
def F_1o := sF 0x30330300000000003033030 G_y [0,2,3,6] 5
theorem H_1o : Bnd F_1o := dSB [f4,s02,s12,s23,s36,s46,s56] H_w
def F_1p := sF 0xf00ff00f G_y [0,1,2,4] 5
theorem H_1p : Bnd F_1p := dSB [f3,s34] H_x
def F_1q := sF 0x303030330303030 G_y [0,2,3,4] 5
theorem H_1q : Bnd F_1q := dSB [f5,s02,s12,s23,s34] H_w
def F_1r := sF 0x3333cccc G_y [0,1,2,3] 5
theorem H_1r : Bnd F_1r := dSB [f4,s01,s23] H_w
def F_1s := sF 0xf00f0000f00f G_y [0,1,2,5] 5
theorem H_1s : Bnd F_1s := dSB [f3,s35,s45] H_x
def F_1t := sF 0x3333000000000000cccc G_y [0,1,2,3] 5
theorem H_1t : Bnd F_1t := dSB [f6,s01,s23] H_w
def F_1u := sF 0x33330000cccc G_y [0,1,2,3] 5
theorem H_1u : Bnd F_1u := dSB [f5,s01,s23] H_w
def F_y : Bound := (M_7,W_7,14,G_y)
def E_y := unpackWitnesses W_7 [4616,265220,527362,791041,1057281,1327617,1606145]
def C_y : List Bound := [F_z,F_10,F_l,F_f,F_11,F_12,F_13,F_g,F_14,F_15,F_16,F_17,F_m,F_k,F_18,F_19,F_q,F_n,F_1a,F_p,F_c,F_1b,F_1c,F_1d,F_1e,F_1f,F_1g,F_1h,F_1i,F_1j,F_1k,F_t,F_1l,F_1m,F_1n,F_1o,F_1p,F_1q,F_1r,F_1s,F_1t,F_1u]
def P_y := unpP 7 60 0x180030144850600181864182060814085020c1030193062c187054a14a851a11204281062048811204281042c50a9429540a1024408902109102240850818205081220441c3068c1930a3450e183860d0508122044818b061c287142c0c1028409102241060818409
def D_y : Nat := 0x11b245a3647db508d48c11911b22c0ae44b13c87a8d90d51b21962f430d708608e10c11b21763642997c82f6b9056d720aa283fe46c7f78a0fea1b1fa42e3f4a507e68a0faed71f3d2e3e72307ca8a0f53141e3a283c6c5078b8a0f15141e053e3bfb417788d8edd179daab83b4c707698a4ed11b1d92363af3507570d8e8a171d15a839a4507318a0e5a8c1c9d193932607154a4e171b1c292c38485c6fe0b8dfa151bd02a379c506ecaf8dbe961b7cb836dd706d9280daf1c1b2228363c6c6c48a0d84d41a983635205c6a48a0d448cda7a2834ea6069c4a4d291b1a4da4349a586924a0d1cd85a062834005c67f09acfc1719f63833e04c67c2a8cf35f19d12c33a3706722e0ce15c19b9b833736266d280cd8d4198caa32ac7064f6e0c9f141939a8327450642680c7ed098f422b1ec506378d8c6d1418d1a831a46c6328bcc5d5c18b638316c5262c8d8c451b18743630ba5d6110a8c184c5818c630246c603118bea1f17d4362fa85c5f5058beb5817c2b02f75605edac0bd8d717a49c2f394a5e46a2bb75f1750902e807c5cb0b8b9613172d2e2e32405c3518b809b1701b02df07c5bd098b7a0716f5262da86c5b30b8b661b16c82e2d89405af6a2b5aa316b13ead5a5d5ab0d8b4ad45691262d1a4c59c078b36125668a12ccb50597118b241f1648362c901c59269ab1d581631be2c635058a098b12909622292c2c635848c0b0623160e2f2c085857e0b0afb5f15f2362bd45e577ae4aed1c95dab8abac705758a4aeb1815cabe2b745e56c8a4ad91b15aebe2b546d5698d8ad317559da52b3c525658c0ac917958e292b1a6c560078abe9b1571262ac85c5584b8aa68f154eb02a6d6054c6a4a9114151ab02a1d60541498a7e9414f41ca9ca4c5364b8a6a9314cc4629906c5328c0a615814be28297a5c52e498a5c0654b40c29695c52b298a560b14a83e29486c529118a4c48d49411a92c60523692a42d3947da128fc5051d4a2a3ad4546d19a8ba325168a0a2ad414441e288d605000f89fe1713fda8a7d93e4fb4849f09013dab027ab504f56a29e89413c9a827803c4f049c9de9713ada627494c4e16809be171375ae26d94c4da2589b4575360ae26c4504d70989ae10d3592626ad604d48a29a2525335a8265a504cb498995581322392634524c66a498cd0131a30262b604c568098b179312292623524c44989860b93081626101c4c2498982135300262605624be4f897a1f12c8362590334b04a0958d812ad2e255d604a9ac094c8c1284a424fc5149e69c93d58125628249c6c4926a09229b1245a924856048fac091c1f12383624735e48b8a491497922929245450488ac090e93921921243560483ac0904d012043e24083c4818a48fb1411f22823da3847a4608f28e91e11923ba324766808ead011ce30235c5046b6808ce90118d18231c5045e8a08b89011703e22d83c45b6828b24f9165a022ba504554b08a894914d21228a4a4508a089f581139b022713c44e8a0899601115c0222d604446c088958110c1622102c43eaf886f5810d5b021ad60434ac085f5810b41e21656042aac084958108eb0210d60420ac083f5c90789e20c143417ac082b5810504620a07c4140d88281710501e20a03741126682114903e28206b424086a080d58101628202b404055188088ed00da0200a304018a27fed40fe9181fd3513f56a07e6d00fcdae1f883f3f06a07d88c0fb1a01f334e3e1ac07bf180f662f1ebd723d68e47ad5c4f56381eac523d54e07ab180f46311e657c3ca8bc78f148f1e361e34603c48a4787180f0a2f1e0c523c18a4780d40ea4961d44523a48c07468c0e8e281d0c503a08d873e940e7c461ce87c39d0d873a170e741e1ceb5239c2a4738154e72b01cdb5e3988a472e178e5c2a9cb8523978a072d580e42b01c7c6038e8a071cd08e36281c645038b8a0712d40e26361c408c3860f870c1b0e182e1c302c3864a470a154e16b01c2340384680702978e06291c03523800aa700d08dfe281bf34237e8a06fa4c8df1a01bdc603778a06ef140dd2be1b946036eaf86db580daeb01b546036a8c06cf5f0d9ab01b25603638c06c6d80d8d301b116235d0d46bb5f0d712c1ae15835a8d86b2580d5ebe1ab2583568da6ab1b0d55251aac5d3538a26a5140d49271a946c351af86a11b4d3e361a7c5d34d0b8698590d2cb21a5164347700683180d01b01a046033f2c067c180cf83e19e854334ac0667580cca301995603308c0660980cbeb019707c32e07865cd40cb0a6195b5232ab0064ae00c96b0192360324ac06475f0c88ac1910583220b06435e4c82b89902723204e0640578c82b918fa7231f4a063e5f8c7eb918f07e31e2c0634180c693018c250318af8629580c49b0189560311ac061f580c3a39186c5230d4e461a948c363018626030c8bc617148c2d29185c5230a484613140c21b6181c7d3020f86000b0c003617f88c2faad45f3188be5b117c88c2f80f85f01b0be03e17b05c2f40985e8d00bce361792502f21185e01f0bc03617805c2f00785e0d08bbc279778452ef0865df580bb8a61771332ed6a25d7140ba9a0174b502e82c45c95f0b8d2c1719582e22c05bf5f0b792c16f46d2dd8d85ba928b762e96dc512da8a05b4d40b692716d46c2d84c05b1588b522e96837d2d00745a11f4b3dae967b502ce2b859a170b342696604c2cc6a4596554b2caa165a642c72a8589600b0dc0161d602c26c0585580b02be15f9582bfaf257b5c4af53915ea702bd2bc57b5c8af13915e2502bc2fc578580aec3e15cd722b80da5701b0ae0b015a0602b44c0564940ac84615788c2ad1185581f0aa42e15483c2a9af854f580a95b0152c6c2a4ac05465f0a8caa150d602a08c0541580a74be14ec7229b8a45369c8a6d2914d95e29b8c0534980a68b614d08c2990f85320f0a644614c08c29709852f148a59a914b15e29609a52c908a542294ac502946a0528980a4ab014887c2910b85220f0a462f1484522904a45211b0a3e2f146d7228c8e45195c4a2e38145c5228b4e05171b0a2a301434622820f85041f09febe13dc6d27a8d84f51749e22f13bc522778d84ed1489d230139c5e2728a44e51489c52e936b592696824d20c89a6281340392654f84c84a0991a093193e2632904c2d249809f12f13325ead24bb9c0971b612db5c25b0984b40f09681612d04c2592664acd7895230929c512514a04a090c93628925a5024a8a048b1409082e120b4124027c48090c8cd2411704022e2b84564b08af381156702296b84539c08a04611406c2280584509288963091204e2248a0444d0c882b010fb5d21f6b843ed64875a090ec6021c8c2432d44855a490ac502140b8426d44849a090913e2126bc42314083ab110657020badc41558882ab1104a302052d840a9b08112e10224c20405840607080c4610106c2020b8404130809191009401ff6a03fc5b07f89e0ff2491fd4863fb1707f1288fda411fb27c3f20f87e1ac8fa3411f44923e71407c8360f92511f12d83e02307c0360f802c1f04a03de5307be360f73481ee4923dc9207b8160f681c1ed0b83d81b47ac360f584d1eb0983d60f87ad180f394c1e74983cc0b07943e0f184c1e34a43c416478a290f04601df4c03be48077d2f0ef4601dc8a43b8980771290ee45e1db8a43b694876e290ed35f1da6a63b4948769290ec9521d98a43ae57875e290eb07d1d60f83ac17c7582f0eb04d1d62d03ab608752b10ea5701d3adc3a55887482f0e8d621cfae639d1c873a290e73721ce4a439d5c07344e0e6c601cc8a4398980732b70e5d621cb1183961b872e2f8e545e1ca8a639514872ab10e488c1c90dc392170726290e42381c746438c0e4719a08e2a3e1c546638b144710270e22521c30a6387580705a80e0a6c1c04983804c0700ae0df93c1bf03237e0606ff380df3401be27837c8c06f4b60de94c1bdac03781706f01e0de02c1bcce03762306ec3e0dd86c1bb4903748c86e1a90dba5e1b711836c1b86d9a48dab431b56a2368d406d11f0da2391b44663688c86d0198da5601b38a23661386cc9f0d91391b22663644c86c81c8d90331b20463624886c0118d82391af8c235cd086b9a10d6c511ac6a23591446ae280d52601aa4a0354d446a5a08d4a3e1a9464350d0469e280d32501a628034ad406909e0d20191a46823468f868c990d19421a20863451406812e0d01411a049c33e53867ca18cf94219f6a433d580675a88cea3219d27c33a4c8675af0ce35319c6a4338d8066da80cda3c19b8c0334900668b00cd05919a6c0332d40664ae0cc93c1990323331486612f0cc15219868032e8c465dae0cb24019609832a0f0654170ca82c19503832b1406512e0ca04c19468032617464c2e0c983d193684324538648a48c914319228432410c64a280c8a3919146632292063d180c7c6018e8a031cd00635188c6c5218c6a4318978631290c656218b8c431714062c460c586e18b0b83160f86281c8c503318a0643149f46213e0c426d1884d83109f0619360c33601844fa3049f0609368c126d1814d8302974604218c035c17f49c2fc5205f2288bdb5017b49c2f69885eb380bcb40179ac02f19c05dc460bb87c1770782ec0b05d9a00b9a6e1738b22e514c5c9a90b93421718c02e0d085c2288b7d6016e4c02dd9c05b6380b6a4c16d8a42d8d485b12f0b625216cac02d6d085aca10b5c5e16a8a42d4d085aab00b4c601698a02d2d045a6290b4230167ce02cd1c059a280b30201668b22cb14c596300b25601638a02c6d0058c9d0b11321616b22c0d04581a00afa6015f4602be56457eb80ae56015c8a02b894056c260ad4611598a22b2d08565270acc501576802ae0b855eb00ab2501562802aa4c8554460aa03c1540582a914454da10a9a4e15309c2a610854c1e8a983c1536822a48c85489f0a91521512b42a158053d300a7c5214e6bc29c948538a98a756014d28029b9c052e380a5e7014a27829360851eb10a3a821474c428e58851c310a3d701464e028c5c0518380a309c14511828a1b05141e0a282c1451382895b850eb10a1a621432c4286270508360a104c142ac4282d88505370a09621410c42839c04f1ae09e26c13b4982761704e81609d6701391382722304e43e09c86c1390b82720b04e44609c07c1380d82701304e01b89ab421342862691404cda089983f133066266d384c9a18993421326842635804c22809834013068625f5804b9ae89735c12e8c0258d004b11809615912c4962528c04a09009404b1288c224f18049628092b401256a2246d2448c99091c501222802441704841e090b511206822408c84809f09003f11f68023c8c0479a888eb4911d26423b140470a008e07c11a058234d044651908c93e11909a2320b4465af08c4521156bc22a54c4562808a14011449e22718043ab108616e10cae62171c842e2908597210b0bc21614842eb808509c10a8c02131484243008488c1080f82100b0422b7083d621072dc20e23041c37083d621062dc20c2304183708305c10607820d148414a00819420fe8a01fa04c3f41807da600fa4a01f45003e62807bb500f72581ed1403d63607a1500f40a01e80f03cc1607988c0f10d81e21703c416078a520f02b01e05483c02a8785620ed6801da9b83b6290763520ec2a41d81783b02a8760520ecac01d6d083ae2f0754520ea6841d55803a628074c520e86801ce90039eb80735600e68e01cd180399260734500e56a01ca8f4396290722520e40bc1c8154390290725600e34841c717838a290712420e2ac01c318038628070b600e16801c0580382b806fd600df2b81be4f037e2806f14d0de25a1bda30376b706d5620da8e01b3180365b806cd6e0d8ac41b1188361b106c4700d78c01ae98035eb706b5620d68c41ac988358a806a8500d5d181a85a0352be869d7c0d32b41a71b034a2e868c610d04c01a05383422f867c5e0cf8a619f14833d29067c610ce8be19b17833629866c520cd2c81999c032f380655700ca8e01959c0326b8064a700c82e01919c031e31062a820c54c418a588314370628620c54e01885c03104606185c0c30781860b030c4e06084c0c1ac4181188301b106026e0c02c41801b83003106005d0c04a417e5482feb005f3600beac017b6082f2b105e2820bc4c41785882f2bd85dd730bb2e41765482ec2905dd700ba4e01745c02e84e05d1600b92a41721802e43e05c02c0b8adc16f5882dd3105b9620b7ac416cd882d8b105b08c0b60dc16c1702d81e05b4520b54a416a5782d52005a46c0b32a0166d742c9ae05902c0b103c1620702c44605786c0af0b815e0b02bc3e85707c0ae0ba15c1702b82685704c0ae03a15c9082b4278568450ad08615b1402b0918563420ab260154d802a5a8054a400a802e151a3029cb4053d7d0a6af814c56829a2e8524610a34c014653828e2f85145e0a28a61451482892905147c0a12a0142db4282be84fd7c09f8da13d1b0279b684eb5d09d6b813ad342712904d95509b2a8137580269b004d2700998a41319c025eb004b582095ac412aa082553104a96e0952c412b5ec252b984a1720942a412817c2502f04a0530940a41295c024d38049970093138126580248a904919c0911381222302443604883c0910fa1201f02402e84802d0900581215b823eb1047a6208f2dc11e58823c46847d6208e6c411c9b8238b704716208e11a11c2302383704706208e0ba11c0f42381e04745208d4a411a5782342f84685308d09a11a13c232b9845c7208b8a41165c822e3584546308a8c01131482244684488c08931810e23021c3e04385c08705810e1b42183604304d08603a10d17c2162f042c530858a410a1f42142f842c520840fa10817c2102684202d08427c1064cc20da084093e0818a21005082003684006c08009c1009381fe2883f24e07e4860fc4a01fa2c83ec5307d0b80f81381f01603e67007b0bc0f61381e82483d04307a27c0f24cc1e5a483c361077ac20ed1841d62883ab5007549c0ea1b01d01e03a4510738a20e4d401c92703934107127e0e24f81c62883814e0702840e01741c02703802d0700580e0d241bda1837d6006e6a20dc4f81b9af036b5306d6a40da9441b12483624306c4620d91481ad2f035a5306b4a40d71641aa298356700698c20d25201a4a103484e0690840d31b81a2318344620688c20cf14419ca7033d620668c00cad64195a08328600650640ca1b01901e0324610638a20c650818c2e83185c06309c0c60b418c16031d620628a00c4db8188310316720611380c21f81843603083c0612700c00e41801c03013205f07c0be0e417c1902fb4105e4800bc4f81789982f35c05d4820ba8e41742702e02c05c0380b914416c2702db4105a0ba0b41701681f82d03e05a0660b45481642f02c8590590a60b2148164ac02c0590580b00b04c81581f02b0390560700ac0c815ab102ab620554600aa5b8156b102a3620544dc0a89701512602a5620530dc0a60b014c0e029e720521380a41f8148360295620516c40a22341444602886f0510dc0a21741442e02884d0510980a2d24141a18282420500860a158013da8827a3204f27c09e4e413c9982793204f07209e0cc13daf02735304e6a409c8c81381982745004d68209a48c135a182624904b4620964c012e3082545104a6c0094d40128a702513c04a6820929001249f82493e0492660924b41262902425e0482a4090500122b1023b620476a008e98811cb702396204727808e9081182702304904608608c10811a29022b5204568008a97811529822a5204546208a48c115a18222490434860871b0109248213520414be08297810529820a520416bc0809481009002045903f8a607e9480ff3801f24203e29007c5080f82481f46e03d8c407a9080f6b001e46103c8a2078d800f12701e24303cac40771880ee2801db6203b6800769b80ed3181dd6003a8a20749080e9ac81cb410392c00724c80e6b881c5610386a40701780e01e81c03c0388a206e9080dc2781b84e03708606e0b40dc1601bd620366dc06c5880d8a001b062036ce406adc80d53901a97203513a06a2700d43f01a8720350da06a1b00d41e81a83c035692068d0c0d2b0019b5103307e0660f80cc1c819833033064066d780c9a98193520328a4062d480c5a0018a300312a60631800c1ac81834103026406092c0bd24817a3102f04405f1840ba2881724202e0ba05c1700b82701702d02e05805cd040b49901684d02d07e05a0f80b41981681d02dac40591400b1b701614002c0c40591480ad2f815a5e02b4a40575880a8b701516202a11a0542300a83781506e02a0c40541740a81681502c02a49c0521080a62901435e0286a6050d480a22901395202728004e17809c298138520278a404c948098ac0131520260bc04c1640982a813052026ac404b1b809631012a42025ac4049188092280123620246a00489b809131812262024ac404718808e28011a620232dc04658c08cb1011d7e022ae40451c808a300112720224c00445c8088b001107e0228de0431b808631810c620212c404254008431010850021ce40415c8081b90102720202fc0405c80804e81009c0200fc0401c80803681003d02007804158807d3100f96201f11a03e23007c3780f86e01f0c403e17407c1680f82c01f28403c13c0782700f04901e08a03c10c0782100f45201d4a403a900074af00e95301d2a403b1bc0723700e46301c8c4038588070a800e06f01c0dc038d7c06daf00db5301b6a40375880693100d16f01a2dc03458c068b100d08d01a1180341bc0683700d06301a0c40341740681680d02c01a8a40321f40643e00c85f0190bc03214c0642900c84d01903a0320b80612080b82e01704602e9240592180b56001505202a08c0562980a149013262026d84049a880903e0120660249040441780882e011046023148041a98083410102bc0204f8042b1007c6300f8a201e58803ca100786e00f0c601e18803c2700784300f69201cd0c038a100704e00e09201c10c0382100756200d6dc01ad8c035b100693200d07c01a0e40341980683200d8a4018d4c031a080625200c480018578030a980615200c27c0184cc03229805a4200b460016d780292980523900a04401558802631804c510094c4012908024b100486e0090c6012188024270048430098a4010d4c021a08041320080be0101780202980405200807e0100f80201980445300749c00e10801eb18034520064a400c5480182f80305e0060a600c14801a2980294200509e00a138014218028420050720080cc01229001a5300348200617800c2980185200305c00608c00e298013430022840044c8008270010430020840040f8008198010320026860020cc0040980087f000
def L_y := extLB 12 23 D_y 0x91e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091c10000000000000000000000000000000000000000000091b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009191000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000918100000000000000000000000000000000000000000000000000000000000091710000000000000000916100000000000091519132000000009121000000000000000000000000000000000000911100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000910100000000000090f190e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090d1000000000000000090c1000090b100000000000000000000000000000000000000000000909200000000908100000000000000000000000000000000000000000000000000000000907100000000000000000000000000009061905100000000000090410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090219011000090018ff1000000000000000000000000000000008fe100008fd10000000000000000000000008fc10000000000000000000000000000000000008fb10000000000008fa18f828f710000000000008f61000000000000000000008f510000000000000000000000008f41000000000000000000000000000000000000000000000000000000000000000000008f2200000000000000000000000000000000000000000000000000000000000000008f11000000008f010000000000008ef1000000000000000000008ee18ed100000000000000000000000000000000000000000000000000000000000000008ec10000000000000000000000000000000000008eb18ea18e9100000000000000000000000000000000000000008e818e71000000000000000000000000000000008e618e510000000000000000000000008e410000000000000000000000000000000000000000000000008e220000000000008e1100008e0100008df1000000000000000000000000000000000000000000000000000000008de18dd1000000008dc100008db10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008da100008d8200008d710000000000008d618d518d4100000000000000000000000000008d318d128d010000000000008cf10000000000000000000000000000000000000000000000008ce18cd18cc18cb18ca18c82000000008c7100000000000000008c5200008c4100008c3100008c128c018bf1000000000000000000000000000000008be100000000000000000000000000000000000000000000000000008bd1000000000000000000008bb28b92000000000000000000000000000000000000000000008b81000000008b7100008b52000000000000000000008b418b3100008b1200008b010000000000008af18ad28ac10000000000000000000000000000000000008ab100000000000000008aa1000000000000000000008a91000000000000000000008a8100000000000000008a71000000000000000000008a6100008a518a41000000000000000000000000000000000000000000000000000089f5000000000000000089e1000089d189c189b10000000089a1000089910000000089810000000000000000000000000000000089710000000000000000000000008961000000000000895100000000000000008923000000000000000089110000000089010000000088e2000088d188a30000000000000000000000000000889100008872886188510000884100008831882188020000000000000000000087f187e187d100000000000000000000000087c187b187a1879100008781000000000000000087440000000000008731000087120000870186f186e10000000086d186c186a2000086910000000086818671866100008651000000008641862285f30000000085e100000000000085d1000085b285a18591857200008552000085418531851200000000850184f10000000084e10000000084d184c1000000000000000084a20000000000000000000084918481000000000000847100008461000000008451000084410000843100008421000000000000841100000000840183f1000083e183c2000083b183928372835200008332832183020000000082f182d2000082c1000082b100008292000082720000826100000000000082518241823100000000000082120000000000000000000000000000000000000000000000000000000000000000820181e200000000000081c20000000081b1000081a1818281710000816100008142813100000000000081210000811100000000000000000000000000008101000080f1000080e1000080d180b20000809280728061805180410000000080310000000000008021000080027ff100007fe100007fa47f737f437f317f037ef17ed200007ec17eb100000000000000000000000000000000000000007e9200007e810000000000007e717e5200007e41000000007e3100000000000000007e2100007e117df2000000000000000000000000000000007de100007dd17dc17da27d917d817d53000000007d417d1300007d017cf17cd2000000007cc17cb17c830000000000007c717c617c517c417c317c217c117c017bf100007be100000000000000000000000000007bc20000000000007bb10000000000007b9200000000000000007b8100007b627b4200007b2200007b1100007b017af17ae100007ad17ac17ab17a8300007a710000000000000000000000007a527a327a217a110000000000007a0100000000000000000000000079f1000079d279c1000000000000000079b1000079a17991000079810000000000000000000079717961000079517941793179210000000000000000000079117901000078f1789600000000788178717861000078510000000000000000784100007831780377f177e1000077c2000077b1000000000000000077920000000000000000778100007762000077517741000000000000772200000000000000000000771100000000000000007701000076f10000000000000000000076e1000076d176b276740000000000007661000000000000000076510000764100000000762276110000760175f175e175c275b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075a17591000000000000758175620000755175417522000074d574a3749100000000748174447431000000000000000000007421741173f273e173d173c1000073a2739100007345732273020000000072e272b372a17282727172617251000000000000723200000000722100007211000000000000720171f1000071e171c20000000071b171a100007191716371510000000000000000713271120000710170f1000070e170c27093000070817053704170317012000070016ff16fe16fd1000000006fc1000000000000000000006fb16f926f816f626f51000000000000000000000000000000006f416f316f1200006ef26ee16eb300006ea16e916e8100000000000000006e626e426e316e036df16da56d646d420000000000006d2200006d020000000000006cf100006cd26cc100006cb16ca16c646c426c136c016bf16be100000000000000006bd16bc100006ba26b9100000000000000006b816b536b2300006b1100006af26ae16ac200006a756a346a126a01000069f169e169d169c100000000000069b169926981000000006971695269230000691168d4000068b200000000000068a10000000000006873685268416822680267d300000000000067c10000000067b167926772000067616742000066f566b466a10000669166630000000000006642000066220000000066110000660165f10000000065c3000065b10000659265816562000065516532000000006512000064c5649364636451643263f463d263b2000063a16364633363210000631162f262b462a1000000000000629100000000000062720000000062610000000000006251623200006221620261f1000061e161d161b261a100000000000061910000000000006163615100000000614161226102000060f160e1000060c260b160a1608260536041000000006031000060216011000060015ff1000000005fe100005fd15fc100000000000000005fb1000000005fa15f915f720000000000000000000000000000000000000000000000005f6100000000000000005f42000000005f225f115ef25eb4000000005ea15e8200005e7100005e615e3300005e125e01000000005df10000000000005dd25dc15db15d835d71000000005d6100005d515d415d225d110000000000005cf25cc35ca25c645c5100005c415c135bf25be15bc200005bb15ba10000000000005b825b715b525b415b045ae25aa45a825a715a250000000000005a0259f159e1000059c259a200005991596359510000591458e358a4588200005862580657f157d257c157a25791000057815735571256e356a4566456245611560155e255b35592557200005552552354e454b354835444540453f1000053e153c253a25382531752e352865271525252415222521151f251e151b351835171516151425131510350d350b200005083504450314fe54fb34f834f444ef54ec34ea24e824e354e034dc44d664d3300004d124cf24cd24c944c364bf400004bb400004b9200004b8100004b534b234b114b014af100004ae14ab34aa14a824a714a434a22000000004a0249d349c149a2499149724943490448d348a3486448514841480447e247d147a347914781476247240000000046f346e146d14694000046634642462245f34587455345414531451244d444b200004492448144710000441643d4438543714334430342b5000000000000000042924272425241e741a400000000419141724134410340f140c340b140830000404400000000403140033ff100003fc300003f933f723f523f143f013ee23eb33e9200003e723e253e11000000003de33dc23db100000000000000003da100003d823d263d023cd33ca33c553bf63be100003bd100000000000000003bc13ba200003b913b723b6100003b423b313b213af33ad200003a943a54000000003a2339c639a2397339523941392238d538a338553832380337c437a237643733372100000000370236d3369436633624360235e235b335a1359135633515350134c434b134a13473345234323421000033c633a233640000334232c832a232823271322531d53194316331423104309730633051303230122fe300002fa42f372ef42ed22ec12eb12e922e722e522e2300002e112de32d952d722d612d422d222cf32ce12cb32c922c812c712c612c512bf62b782b342b122ac52a752a16295c28f628e128a428822844000027f527b42756270526e2000026c2267526612624260225d325b22583256225512541253124f424d224c12493246323f723d223a32373233422f422d2227622432213220121b52192211820d42085205320141fd41fa31f731f521ef61ea51e7300001e251de41d951d541d141c7a1c341ba91b551b231b111ae31a861a2619e41977192518a8189118721852180517d317a31755172316c61657162315e41586151714c5140c13e21377134312f512b4127411f81187113510f4104b10220fe40f860f080ec40e480dd70d490cc80bfd0b4b0ad70a7609f809b408cf0839082107f307d207a307910772073406f406a5060a05970509046a043303f4034b029b026301e80186016200e8004a00130001 0xb1202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000588820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c42080000000000000000000000000000000000000588010000161d0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c34180000000000000000000000000001619040000000000000161806c2e08000000000000000000000000000161606c2a08000000001614040000584c100000000000000000000000000000000000000000000000000000000000000000000000000000000000002c2408000000000000000000000000000000002c220800000000000002c200800000000000000000000000000000000000000000000000000000000000000000000000000000000b070400002c1a0d8301b05836090ac0c18000000001604080000000000000000000000000000000000000000000000000000000000000000000000000002c060800000000000002c040800000000160106c00080000000000000000000000000000000000000568c1afe8600000000057f010000000000000057ec1000000000000000000000000000000000000000000000000000057e81000015f9040000000000000000000000057e01afb835f60400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057d4100000000000000000000000000000000000000af98400002be21000000000000002be0080000000015ee08000057b020000000000000000000000015ea08000000000af4835e8040000579c1af20600002bc60d7842ad48200002bc00800000000000002bbe080000aef0200000000057702000015c70400000000000000000000000000000000000000000000000aed04000000000000000000000000000057641000015d8040000000000000000000000000000000000000000000000000000000000000000000000000002bae080000aeb0200000000000000aea820000000000000000000000000000000000000000000000000000000000000000000000000000000000000574c2ae8855cf08000057381000015cd06b98080000ae408000000000571c100000000000000000000000000000000057142ae2020000000005708200000000000000570410000000002b8008000000000000000000000000000000000000000000000015be0ab78156e82adc055b50eb680d6cc10000000002b5e20000000000000000000000000000000000000000000ad70200002b561d6a81ad4835a806b4e080000000015a606b4a080000ad2020000000000000000000000000000568c1000015a206b4208000000000000000000000000000000000000056801acf040000000000000000000000000000000000000159d040000565c6acb0359506b280d64c10000000002b24080000ac8820000000000000000000000000000000000000000000000000000ac80200002b1e080000ac70200002b1a080000ac60200002b160800000000000002b140d6241000015880400000000000000000000000000000000000000000056143ac1855820400000000000000000000000000000000000002b00100000abf8200002afc080000ab40357d040000000000000000000000055f010000157b04000000000abc85578040000000000000157704000055cc40000157204000055c0200000000000000000000000000000000055b82ab68200000000055ac20000156a06ad20800000000000002ad0080000ab382000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab30200002aca0d58c2ab08400002abe155781aae8200002ab80d5682aac0400002aae08000000001556040000554c3aa88555006a9c1553410000154c06a94155241aa40354704000000000aa2840000000000000000000000000000000000000000002a86100000a9f8953a14000054e41a9b855340ea660d4c03a970552d06a56154a81000015270ea4a154901a910400002a383546c1a8c8551806a2c1545410000000000000000000000000000000005450100000000000000000000000000000000054443a878550e040000000000000150c0aa121d41c20000000002a0a1540c20000000000000000000a7e02000000000000000000000000000000000a810200000000000000a80834ff0a9fc0d3f41a7e034fa0800000000000000000029f0100000000014f50e9e41d3bc3a76854ea0e9d01539c1000000000000000000000000000000000538c400000000000000000000000000000000000000000014e204000053802a6f0400000000053702000014db0400005368100000000029b2080000a6a0b4d20a9a01533c1a67034cc0a9960d3281a64054c50e988080000a60874c004000000000000000000297e080000000014bd08000052f01a5d834b80e96c152d41a578d4ae0695a080000a56034a90e950080000a530400000000000000000014a40a9460d2803a4f0400000000000000a4e8349c040000526c10000000000000000000000000000292e2525030000000000000052443a4784000000000000000000148e06914252202a430400000000000000a42054830690210000000001480068fc1000000000147a128f20d1d0500001473068e40d1ac7a340746608000000000000014630e8c21516c6a2c074560800000000000000000028a810000000000000000000514c1a288544d128941d1202a2304000000000000000000144504000000000000014440400000000000001442080000510410000143e0e8761d0e81a1c820000286c1d0d02a190542d16856150a42a120a000028421d0783a0d094190682e100000a0a85414040000504c1000014100e81c1503020000140b068140d0241000014060e80a0d0101a0104000000000000009ff873fa167ee1800009fa073ef167d624fa039f3053e5067c41cf7c3000013dc0e79c0cf6c19ed033d51400004f501000013d20a7a014f3c19e7033ce0679a0cf2839e3873c40e7841000009e0833c1067800ceec59dc840000276a24ed019d8873b00675c14eb02000000000274c34e9029d00939e0a73814e6829cc833980400004e5c1000000000000004e4859c8820000271a24e1879c205383067040ce0419c00337f0400004df429bd07379066f00cddc19b988000026e40cdc4100000000000000000000000000000000000000000000000000004dc019b68736b0a6d214da019b286000000000000009b2033620800004d8029af0535d0400004d7019ad8335a040000000009ac820000000004d5449aa033501269e0cd3819a58734a066920cd1839a2053420a67c24ce8499b873340e6660ccc039970532d0665614ca81993873231264408000000000000000000000009908331f0a6381cc6c198d020000262a2cc4839878730b1261214c10597e112fa0a5ea2cbbc6977020000000000000000000000000000000000000000000000000000000012ed0400004bb01975052e6125bc44b70296c872d60e5aa080000968892cf0a598180000000012c51e58610000095f892ba165720cadc295a852b404000000000959040000000004ab849548b2a70a54a14a883000012a10400004a7c294e072981252e0ca5420000128e1c00004a2c3945032890650e100000942852830a4fe249f8193e0527b064f018000093b0527408000049c4300001270064de08000000000000024da149ac200000000024d21499c2000012650a4c80c98c1000012610a4c008000092e0925a0a4b20c960192a86000024a6149481928820000249c1c93419258524a0648e18000092302000024881000009208723f0a476248e0391b052330c0000000000000123204000048c419180322f0400000000000000000000000000000000122c0c0000000000000000000000048a8200000000000000000009138722604000000000000000000243c44870290d052170e42a10000090a0200000000000000000012120a4201483829060520b064140800000000000000000048184902040000000004808200000000000000480028ff051fb0c000047e428fb851f40c000047c048f6871eb0a3d21479c2000000000000000000000000000023cc0c794100000000023c61478428ef851dd0800000000000000000000000000008ee031db04000000000000011d90a3b008000000000000000000000008ea871cf180000472c48e30b1c40a384100000000011be1237a0800008de0200000000000000000011b7163662000008d884000023563000008d5031a90634e14698100000000000000000000000000000000000000000011a2123383466828cb091930e32214640100000000023143461c38c08d17d122f6145e818bc05174122de2c59c88b285161122ba2456838ac83154162a60c54038a704000022981451c58a1891400e274300000000011380a26c10000000000000022681000008998312f122581800008930d125062422448010000111e0a2322c458388a051110e21e1443030000110a0a21010000000001106080000441418800a000021fa1c3ec287c850f70a1ec0c3c84878050ef061da143b01875050e80a1c62c3842870030df061bc0c368486c050d31619e243342865070c612188143043860030bf0617c0c2f0285d82000021740c2e4185c030b704000042c46857850ad0a156142a42852890a20e13e1c274284c890960c000042541849850920612010000084782000000000000000000000000000042285844050860800004214182082000000000420c20000107f120f81c1e0483a0906f160dc0c1b02835830680e0c62c178500000000020b814164382b85056060aa08000000000000000000414c28270b04d040000411c6822060000208414104181f0703d060780800000000103812068240c040000000000000040b43816030251e0441c070680b8b0140c0000404430000100d10000040301804870060e0022bff837fd86ff909fe63000007f90200001fe20bfb837f48afe60dfbc43f5c77e90afcc19f9023f0c57e006fbe09f761bee037da86fb405f6023ebc17d684fab09f5213ea0100000fa609f4813e88200000f9d15f2c3be3c77c390f8119efa23dec27ba0ef6a29ec833d7087ac86f5511d460bd4c27a70af471de7c4bcec379c06f3705e6623cbc479606f2811e4c13c90279104f1f0de3623c60378a86f120de1e1bc30300000f090de0c18000078108efb1ddf018000000000ef50ddd84bba0477208e8d0400003b84376d0eed809dac13b50276982ece15d922bb1c200000ec509d880bafc500000eba15d6833ab08754860000000003a94475202ea30400003a8810000000000000000000000000000000000000075082e9b19d340ba58474a0400001d1e2ba38174682e8b09d1408000000000e870dd06239f8573b8e00001ce81b9c0473782e681dcca1b98c273006e5e09cb42395457278ce4a15c84438ec771b88e340dc6020000000000e2e09c4a4b880570e08e190dc2c1b85020000000001c1e2b82c470388e040dc0413804100000df921bee137d036f904def0dbda137ac200000dea05bd20b7a0100000de705bcc0b79416f202000000000378c1000000000000000000000000de00dbb62b75c46ea06dd10db9e1372c46e484dc709b8a1370836de0cdbb05b6c2b6c846d882dae0db58136ac10000000001b4e2368c46d084da005b3c13670200000d9b05b321365c26cb02d9505b222364016c782d8d09b180b62820000000001b0a2b60c26bc94d7709ada53580d6ac8ed5511aa02b52c56a20ed3e19a722b4d0569610d2325a3a33460568a86d0f19a142b410667d92cf80d9e23b3a0967304ce40800000000066f8acdc0d9b410000066b86cd01d9962b2f8d65d08cb611964232c0265686ca9119443b270664b0cc9115912431f8b63b10c6c298c843188262e8ac5a0d8ae1b158162908c4e118981312c162484c402586e4b0c0761314c201983043050460808c0c118121b020160286c020d7fa2afdc65f51abe4197b062f4475e58cbbb4177212ed445d78cba9197443ae6495c812b8f0571a12e1875be14b790d6ee12dc465b784b6c0d6d412da415b18cb5d196b41ad3cb5a588b4a056920ad10559c18b302165a1ac98758f8eb152961262bdd257a84af1115d632b88956e8aac36800000000056084000015800aaf4355e02aba0800002ae0200000ab3155601aa94b54f0ea932d5201aa38254586a8a0550e1aa04653d0ea71254da229a4452f94000014bc0a95885280ca423947a2a8a1500000a250d4384a864350a0aa10114123a81c250302a01153f82a7e824fc04000013ec127b884f48a9e4153c21a76c64ec849d8053a23a73444e5849c5193880a6f084dc089b31535c2a6ac34d20e9a2093420a67c24cc8c000013282800004c80898c113121a61834c282983093001800004bf0497c092f4125d064b886964352ae6a55814a9089510529c1a53414a602000012921a52014a10c93b1d26c2a4d0249982931092600800004950c925152441a47c348f029191522e12450348904910092162a4281484820000000000000047e1a8f7151e81a3b084738a8e2151c20a37c246c0e8d4111a60800004688400000000000000000008cf09196222fcc000000000117c0a2d49456128a619138522508449828882d0fe4a1d0b4388686b190c642168942910842410724a0897000000000104012058a407107fd44ff221fe013fb827f40cfdc31f90a3ee8e7d520fa029f18a3e08a7b62cf6031ea863d28a79d20f2c39e4c33c70a78c08f1021e0083bd0c77514edc39da453b18c76108eb241d6013ab0475408ea609d2c83a0167391ce6439ca0a3908e71d10e3611c6423889070d10e1419c08837a9a6f110dde11b8cc36c166d218d9639b0c8359226b104d5e11ab033519269928d1c59a0cb33e0e6712ccd241990532f8a65e04cb42196413232663a30c62498a4830e9860d40becb97a4d2f0905da1cba83173472df1e5b038b523968c62ca9c59308b1a3163012c48658414af8415e432ba8856834ac43156c72ab0a54e20a86594f4629a9052540a422146c62889450728a0620000027c164f2189dc213988271084de109b0313582269084c924984392d8c2578e4a33094210000024f064991492e11238923c2c46d2c8ce31184622b944501c872b90c092102040f4480468ff841fa923e9307c630f5cc1e51a3b94475670e4d81c7883891870438df451ba9035d6069a80c9a71910831e1063228c544184982fa3c5d090b847168a02c72858620af4615b8c2af2054a50a70914a10286384f4609dc313a0626d1c4d02898c512f0a254284945091841208a22c544349082120faa61e7383ba5073ce0e2941b24c34a6864540c60a178502e2385ac60af981503c27a9849d60910a1172c21858420407f920ea5419ed8308d0504409d0c12260224803e1a0607008cd00d900139e0105c000800000 0x48f3600c8ea60048e960248e340048dc60248db500c8da50048d950248d3600c8d260048d1601c8c92004880200487a30147994014791401c8c23084872505c84041048c15c047a0211c862401486140048ab70048a3700489b70048a4600489c50348ac6e3489c620489c52048907c048884c747fa30146b8407486a400c85a40747fa40147f940046b8400c879410c87141247e150046b0500479c500479450247e25c6c7f950048687c048585c0486b506c839500485c500485b506c8015074831416c8304174829416c828410485120048492004844500c8435c048425c047895004781400c83a400483940047795004832300482a30048386c048005c5c8207c048206c04770300476840245b840245b040048193c0c8124004811400c80a4004809400c8024004801400c7fa40047fb50047f93c048107c048086c048005c047f83c04804500c7f249047f149047f3400c7e930047e8300c7e03c047e2500c7d270047d1700c7ca70047c9700c7c270047c170047cc60047c450347d46e347c462047c452047ba70347bc62245514c047b07c0c7a83c047a82c5c789500c7a35c047a25c5c78150047a23014771305c77950246b3506479a500479a500479250246b150047905c647987c0c77b500478c50245b94c04783404c7735e1c7734e447725e147724e347715e047714e14772300477b50245b14c245a94c047695c0c76a50245994c245914c245894c0c75a400c752406474a500474c5004752480474c5c0c74250047415004738500c7303c047302c0c7283c04733500472a50046d85c145a14c047203c0c6f03c0c6e83c0c71a7004719700c712700c702603c70a6e0c70a5e347096e047095e04702700c6fa6e046f96e0c6e03c046e02c0c6d83c046e87c046d85c046f270046ea50046dc50046da505c66841146d3507c6cb50646ca50146cb50046ca50146c350046c250146bb50046d04d046c04d646c87c046b84c246b450046b94c0c6b350046a817146a3602469b400c69a4024693400c692402468b407c6835064682502467a500468450146934804692481469b52046845c14683581467b4e0467a4e2466c50245b84c24663500c66250046615004650500464c702465b500c65a500465950046407c245b04c245a84c0c5a83c046386d245e83d0c5e82d5c6515c2463b500c63a500463950245e04c0c5e03c245d84c245d04c0c5d03c245c84c24633700c6327004631702462b700c62a701462b5824613600c612605460b622460b523c61a6e0c61a5e346196e046195e1461a701461370046127014603500c5fa6e045f96e145fa40145f350245984c0c5983c045982c245904c0c5903c245884c145eb50045ea50045d07c045905c145c04c045c87c045885c145e370045e270145d350045d250045c350145b350145ab50045aa50045904d045884d0459450145a04c045a03c145935004592502457b700c57a70045797024573700c5727004571702456b700c56a70045697004574600456c503457c6e3456c620456c52145637004562703456462045586d245503d0c5502d045501d64541602c48a4014481401c4aa300c4282c142814004271301c422407426b401453450742435083c9a501424150041d13023c98501c1fa40041c0200c52151041b820041a9300c191301c20340041a930141c95004170301415a600415230141396004131300bbc03014141501c1dc606c1296004129406c119502c21a401c3e340044c86c8425a3084252308424b5003c82500bc993c044f35c1410150044d06013a2250844e88c044e87c044e06c844d85c044d82c140f940140f1402c123508416360140ea600bbc13c140e1501c3ca40140d9402c21240140d1401c3c2308414b60140ba60044b82c741a240140b1407419a402c1f2401409930644aa6c0c4aa5c5c4a96c044a95c64281600c489401c091306427a600c27a500c10a405c4a08c5c4986c5c48a6c5c4235004423405bf385103f38415c4816c044815c64272600c092300c0893004088305c41c605c4608c0c4502c044484c0c07a4004079405c3fb600444b580c0713004070305c3f4605c4408c044387c5c4306c0c4282c044281c235803c5c4286c0c4224c044214c5bf305103ad04123570400438039037503164269500c3e1225bf28511c0693014068301c062400c3da3203ac8401c05a40140594064262601bc8a305c2616013c8930043783803748301c052401405140043f84c1c04930140483064219500c21940043c96c1c01350043d3400c3c25c043c15c5bf205103ac0311c00930043c12003ab8310c211401c0013003f103103ab0210c3a02c04393516423b600c3703c6423250043687d043585d034184d3436c62343506e043505e34365630341c503434c6e3341c620341c52043408c043386c1bfea4013fe9406422a601bfe2405c2296013fe1405bf18601bfca4013fc9401bfb24013fb14064222601bfaa405c2216013fa9405bca860042f06c042d85c042a04c0431c6004314500430b80343246e343146204314520430370042fb723430e71342fc62042f08c042984c042dc50042d46c042e08c042d06c042904c042d88c042884c342e46e342dc62042b460042b45d042b56c042a08c042986c042885c342a4620428c50342946e3428c620420b600c113505bf09600421a4c5bf005103aa84103570400c110390426b500421b405bef851041db600c0435003aa1500426460041d2600c03a4013c8940135384003a6041135304004238395b740310c0335073c834003a5950042493103a48410416151041c140740293004259206420150041b9400425120641fa500c192400c02a30041b350041aa400c12b600c023500424b40042413c13510501350840041a14073ff930641f1500419940042303c0c19240041924073ff350042287c042206c641ea600418a5073fda400422560041825073fa240641e26073fc240042125c03a4031341ea62041ea520bfd240341796e041795e041e2600bfba40041d85103a3841035304003a2031234f050041d92303a1841234e8400c05a3c0c05a3c04159515c129602350050041dc5173c834213c82420351142041d04e03a20421350150041c85c641cc6073c4a4013c494003508400405a3c0c151510c1913c040592c0c12b6003500500c14a510c1903c0416a500c01b6004163500414b40041313c134f8600414b60640bb41041415c03a1051134f050640ec526413b5e640bb52040ea52041395e040b952034f85203a0851034f050041425023bb94023bb14003a0041039f841041214d039f041041194d039e841034e8405c11a5023b894023b8a3d23b8a4c040d15c5c0e13e04110195c11360039e041040d96c13c8232041013e03a2132040ea60040b96013c856013c484c040e16003a2560640f88c640f06c23bba4c23bb24c040d15c0c00a30040c859040d150040c0490c00230040b15c040a8190bffa305bef0516bee95113ee9415bee85103ee8415c0926c6c06a500408a3003f99206bee0515c08b5c0bf8a306c0635014063400bf8a3003f934003f8a306c05b501405b4003f82305c04360040435003f7a30040803c5c03a600403a506bc896013c89506bed95113ed9415c0785d040784d6c0536003f7230040703c6c04a5003f69206bed0515c0706c6bec9515be985104040410405b4c5be905104013416c034602bc3b405be885104034601bc3b406bc826004022336c0314303ff1236bff0331bf823c6be8141040025c5c0024c0400a5c6bec1515be7851040025c13ea13103ff4606beba6003fe08c03fc86c03fa85c03fd88c03fc06c03fa05c03fd07c33fb86e03fb85e33fe46233fdb629beb1626beb15203fac506bc516033fb46e33fac6233fa3629bea9626bea9525bf9a5c03f823c73e71511be71411bf79316be705113e704113f78310bf903e0bf883c73c3b601bc3b500bf7b4c6bc3a6013c3a5073e6a511be6a416be695113e69415bf705d5bf685c03f5a6c03f42300bf41330bf0b6003f0a600bf03600beeb500bedb40039d95003f34510bf3b4e0bedb4203f3a4e03eda42039d14203d804e037504203f2c600befa600becb5073c334003999500bec35003f2340039895003981400bebb5003eba5003f187c03ca86c0beb24003eb14003cad600beaa4003ea9403bf136e0bf135e33f126e03f125e039794033e186e03e185e0bea240039714003f03600be9b500be8b4003969500be8b426bc3242039614203d704e037404203951500be83500394950039415003e086c03939500be7c5003ef24c03e9b6003eeb500be6b4003e396003ecc600be6b406bc326003eda5003d684c03e926003e723003e8b6003e6b4003ec34273c2b4003eb94203c505c03e835003e315033ea36e33e006e03e005e03e845003e7b4173c2b4003d584c03e845003e625103df85c0be5b5173c2b500be734e0be6b4203e5a516bc2a5003e295003e5c506bd524c03d505c03d485c03e50205be488c13e404c0be3b5003e3a500be335003e325003e345003e2b405bd394c03d384c5bbd05c03bc94c5bbc85c0be12600be0a600be024003930400bdfa40039284003dfa505bbd0500bdf24903df1495bbc8500bde84c0bde04c03deb50039215003de35003919500bdc03d0bd883c0bdd83e03dd82e0bdb83c03db82c0bdb03c0bdd2320bda83c03da82c0bda03c03dc350039115003db85c03d983c5bdc46003db04c03d902c5bdbc605bda88c03d006c5bd005c5bd9b510bd923e03d8a405bd8b500bd72600bd6a40231f0400bd62300bd5a40231e040231d84003d5a5003d515103d385003d49510bd3a4003d394003d208c03cf06c0bcd84c03d188c03ce86c03d108c03ce06c0bcd04c03cd03c03d088c03d006c0bcc83c0bd338003d32800bd236003d226003d11600bd083c03cf56003ce5600bd003c0bcf36003cf26003ce16003cdb6003cd16003cc35c0bc7a5003c79505bba8600bc735003c725003cb88c03cb07c03ca86c03ca05c0bc983c03c982c0bc6a4003c69400bc624003c614003cad600bc5a4003c59400bc524003c51400bc4a400bc425003c415003c315103c205d03c846003c3b4003c783f03c703303bd8515bba0600bc2a410bc3a3303c294103c184d03c2b4003b784d0bc224003c214003c1a3003c115903c09495bb98500bc024903c01495bb90500bbf14003bf0405bb9b4d03be83b5bb934d0bbe13b03be03b0bbdb6003bda600bbc03c03bc02c5bba14e03bd05c0bbb83c5bb995c0bbb03c5bb915c03bc84c0bbd24003bd14003bba4003bb2400bba25003ba1505bb984d0bb882d5bb904d03b903d0bb9a4003b994003b8a405bb8b500bb823003b813003b795103b707d0bb002d03b001d03b716c230f14c03b306c03b105c0baf83c03af82c03b646003b5c500bb528003b518033b6c6e33b5c6203b5c520bb4a7003b49700bb427203b417233b567133b4462230e94c03b308c0baf03c03af02c03b145003b0c6c230e14c03b188c03b086c0bae83c03ae82c230d94c03b108c0bae03c03ae02c33b1c6e33b146203b016c130d14c03af88c03af06c03ae05c03ad83c33afc6203ae45033aec6e33ae46233adc6263aab600baab505b9d960039d9505bad46003ad4505b9d160039d1505b7506003750505bacb5003acb4063aa3600baa3505baa26003aa25063a9a605ba99605b9c86063a92600ba9250235783c63a8a600ba82505ba896003a81505b9c060039b85063a7a605ba79605b9b06063a72600ba72505ba716003a71505b9a860039a85063a6a600ba6a505b9a060039a05063a63605b999600bac93c63a5b605ba5a6063a53605ba52605b991605b7f06063a4b600b9f35003ac34003aba6c5b9896033ac4623bab36e0bab35e33ab26e03ab25e8b981625b9815203979400ba4240039714003a3b6003aab505b9696003aa15003a64605b961605b7406003a905c03a5c600351360135394c03a326003a546003a2b605b959605b7e86003a705c03a23600b9eb5003a4b42038f05d5b9f2605b9416003a1b505b9495033a436e339f262039f2528b951625b9515203a1c500351152038e85d038305c03a12515b9ea50638e05d0ba0b510b9eb5003a0a51039ea505b939505b9005d03a0c6003a024c03a1460039fa4c5b9eb50039e23d5b9e4600b96b600b9db500396a60039da500399c600b96360231f14c03994600b95b600395a60231e94c5b7e060039a85c0b9a03c0b99b520b98b420398a42038c85d0b953600b94b500394a503b943620b94352339726e339316e039315e0394c50231e14c038c05d0394c50038b85d0393b50039295c5b8d85d231d94c038b05d0b92a500b9323203929500b9214c039213c0b9194c039193c0b9113d039112d5b914600390c500b8fb50038fa50038d1500367850638f3605b8f2605b8c9600b8e360038b9605b8f5600390360038b16003668605b8786c038f460038eb605b8c1605b67060038e360038d960038a86c0b8db60038da605b8cd605b8c5607b1d14c231a94c5b8206c038cc600b8c360038c260231a14c5b660600b8bb60038ba60231994c5b87c6c5b8246c0367c5c0b86a50038695003818505b884600b862500b892580b85a400389158038594003810400b8a2620b85240038514003808405b8856c0b84a400b87a600387960038206063842600b882585b841605b80060036756c0b83a600366c5d0b8724e038714e0b829500384460038445d038456c0383a600383250036656c0380460038045d038056c037f4600b7eb60037ea60037e1600b7a03c037a02c0b7984c037983c036716c0b7904c037d08c0b7884c036696c037c88c7b1ca5c036616c0b7804c037803c037c08c0b7784c037783c0367560037b88c0b7703c0366560037b08c637694c5b7693c0b7684c037683c0b7d360037d260037c160037b86c7b1c14c037b06c0b7ba60637603c5b7602c7b1b94c0379c60037936003781600376860036105c0378b600377960037706c036085c131b14c0b743600b5f83c037287d036705d0b6583d0b5f03c037207d036b87c036685d037187d036605d0b6503d036502d0b73b800373a800b6483c036482c0b72b600372a6003719600b6403c036402c0b6383c036986c0b6303c036906c0b6f2800b70a58036f1800b6ea800b6ca60036e980036c960036a860336f679336ee713b6c2620b6c252336d16e0b6283c036282c0367560036988c0b6203c0366560036908c0b69a600b68a520b6183c036182c0b67360036726003661600b6103c036102c0b6083c0365b600365160036408c036286c036105c036003c036308c036206c036085c3364462336326203614503361c6e33614623360a623360462035f2507b5735023573405b4205103420417b56b606356a605b569605b190607b56360235635063562600b562505b5d88c235d04c0b5d03c5b5c87c7b55b6023553506355a600b552505b559600355150035884c7b54b606354a605b549607b54360235435063542600b542505b5416003541507b53b602353b506353a600b53a50035784c5b5a06c035985c035884c235803c0b5802c035801c5b5888c235783c0b5782c035781c5b5806c13533505b3f851035604d1352b6013563500352a60135235003522505b3f0515b3e850035404d1351c600351b60135384c234eb400351123034784d735046013504500b4f2410b4ea400b50233034f141034e9407b4704d134f450034e0176b4e460134e4505b4e360032dc5c234b3500b4b250034b15003128505b4c460234ab500b4aa50234d358234a3400b4d2580b4a240034d158034a1405b4406c0312040234db622349b400b4da620b49a400349940032d84103118405b4c56c134cb5823493400b492405b4386c7b48b60234c3586348a600b4c2585b489605b11060032d56c5b4646c23483600b48260032cc5d23473500b4ba4e034b94e032c851134ba602346a500b469500348c60134ab580348c5d134934a034605d0348d6c134836003482601347b500347a505b2d051034585d23463400b462400346140032c0401345b600344c68032c34c5b43360031234c0312b4d0311b4c5b4345d031145c0344b5c0342d6c0344b6c2343a3a0b4393a233fc6013424500b3fb60231f04c0b1f03c233f4600b3f360033f260033e160231e84c0b1e83c031e82c233eb500b3ea50033e950033d87d232a83d0b2a82d032a81d133fc52032d15d033c07d032d05d232a04d231e04c0b2a03d0b1e03c032c95d033b87d033607c032c85d232984d231d84c032d560033508c231d04c0b1d03c032bd6c032c46c032ba6c7b1c95c631c94c5b1c93c231c85c0b1c84c031c83c5b3b16d032b95d7b2914d632913d5b2912d033b07d032b85d232904d0b2903d032902d233d4800b3d380033d280232804c0b2803c032802c233c4600b3c360033c260033b160031015c232784c0b2783c032782c133cc80232704c0b2703c133bc60033286c232684c0b2683c5b3397c033206c2339b80233a3580b39a800b3a2580339980233938023373600b392800b372600339180033716003340603339e7933396711338b7213383705336b622336b523b36a620b36a52333796e1336b721336350033505d23353600b352605b2b0605b2b45d5b2b16c7b1c04c631c03c5b1c02c5b2b05d7b2883d632882d5b2881d232584c0b2583c032582c032d560033288c232504c0b2503c032bd60033208c2332b600b32a602331b520b31a521331b601331350032496c033087c233004c0b3003c033002c232404c0b2403c032402c232384c0b2383c032382c231b84c0b1b83c031b82c5b2e86c232304c0b2303c232f04c0b2f03c032f02c232e84c0b2e83c032e82c5b2f08c5b2e86c132e04c032c16c231a84c0b1a83c031a82c232d4600b2d360032d260032b960231a04c0b1a03c031a02c132cc60231984c0b1983c232284c0b2283c032282c132a460032a3600329160030d95c032788c032586c031a05c132104c032103c032688c032506c031985c132084c032608c032486c132003c032002c032285c132204c032203c3327c6213273724326b621326b523326a62332616e032284d031a4501325360031b85c132304c131f84c031f83c031f85c33214623320b623b2026e0b2025e332016e131e350131f342031e250031c851031a04d031d05d031984d031a450131d360131b04c331ac6e331a4624319b621319b523319a6203184600317c5023173800b1728003171803318c6e3317c620317c522316b700b16a70031697023163720b162720316172031485d031004d230f03d0b0f02d030f01d331767133164621315b70031487d230e83d0b0e82d030e81d030fc6c0310450031386c0311460031145d031087d030f85d230e03d0b0e02d030e01d031156c031007d230d83d0b0d82d030d81d3310c6e3310462030f07d030e85d030d84d130d03d030d02d330f462030dc50330e46e330dc62330d4626308a600b08a5012e20405b0ca6d63081600b081500afb9402ae2b5012e1a505b0b87c030b86c030a85c1ae83406b0b17c130b16c0ad813c5b0b07c030b06c22d804c7b09b611ae7a3212e11327b09470230946012e094022d804012b01401ad7b501afc3482afc25c12ae950130894802ae93003089287b07c602afc45002ae12012af95002ad9401307b511ad723212fa833029c930030582372ac3506307b4812ac150029c1307304b51130334172aa23212a893212f98321303c50130335012a814012a71302212840017f03073043511302b4172a9a3212a713212f903222ff56172a6c5272f8b5212a6a52029824012f8952030505e12f70527302570130256072a5b50820f25012a59500297130220f05012d434c1a9a2500b0116102968201a9ac50029624012d401c1a99c600aff3701297a600295a401a9fa4002920207291d6272f4c627300b6e72efb621291a62028fa5012f4962130086e12ef8621a9bc6082efb521290260028f240030004c0300360128e150028d13009fa030128d950028c93009f983002ffb4e128e94212f3842028c12009f88201a9b3506a8b150028b1306afe85d02fe83d5afeb60128a150028793009f303002fe34e1af5243128a94212fd8425afe260028712009f202009f312d128984009f212c2a9f350128925002fd95c09f313c02f086c02fd05c5af404e02fc02c5afdc6012869401ad0b4009f393c21f384c09f193c02fc82c5afd460128894021f384001f113c5afc86c5afc3511ad0232128604012850401284050128303012828501282040128483012838301acdb501281a5002f307c82ab350128125002f894202f804e02f704282913601280a6002f497002ef87082a93400a1293c017f01882a635012802500a0f13c127f95002f4070127f25082f689c82f607c82f585c2a93340127ea402a90b60127e2602a8bb50127da5082aab50127d25009fa13c2a9eb50127ca5002f395c09f993c02f086c02eb05c127c1401accb4012f016c09df13c02f006c21df04c02f2b591acc232127b93202f003202f10602a9e240127b14002f08601acba32127a9321acb23072953501279a5002ef06c02ed02c2a99350127925002ee05c02ec82c72a534021e504c02ed82c72a4a321278932127814021e504072a4232127714021df04032eb06202eb0521276930127614002ea89c02ea07c02e906c02e883c32ead7202e956032e9d7e32e957232e8d7262b02500ab024062afa700aafa600ae2a501a752405ae797c5ae727c02e523c62af3700aaf3600a883505aaf27002af26002882505a571700257160022f9500ae583c5ae489c5ae407c62aea600aaea500a75a401a6fa3002d014c5a56861025685101da841118284002880395ad7b5102d7b410ae223e0ae1a331a6fa3202e213e02e1933126f9325a56051025604101de83e01da03301828325ad736002d735002d034062ae1600aae1505a55861025585162adb700aadb600a753405ae117c5ad6a5102d524102df2310a7492202748225adf46c02cfb48017f2480a7413002740305ad636002d635002cfb405adea615ad526002d5250017f2400a73a400a72230027394002721302180040017f0305ad4b5102d4b410a73232027213201d98325ad435102d43410a71a320271932017f03262ad3700aad3600a713505aad27002ad260027125001d9150022f9485ad3c7002d3c6062aca700aaca600a702405aac97002ac9600270140217d0400a6fa40026f9405adc06d02dc05d02db04d02ce04c5ad33610a6f232026f13202da83e02d98325ad2a510a6e922026e8225ad247002d24600a6e240026e1405ada87c21798405ad1b6002d1b5002ce3405ada2612179a3d5ad997c217994c5ad909c5ad887c01d785c0ad803c62ac2601a6da400acda321a0c2305a5506101d4041217904002c4839019583102d445c1a6d130126d0301a6cb500acd342126ca5002cd24201d395002bf9420ad483c62abb701a6c3501a0bb405aaba70126c250120ba4001d315002c414801951401a6ba40126b9400a9fa401a69230629f2600a9f2501a66a4002cb96c5acb95c02c926c5ac925c017f23c0acf03c017f01c5ace88c02b706c5ab705c62ab2600a8ba501a6624002cca3002cc16c5a5486101d204162aaa600a9ea501a65a4062a523002cb96c32ccc623acb26e92a52620acb25e62a525232cb16e8aa516202cb15e5aa51528a540635a54053025084101d18310a9e1401a65130025004101d103102ca26c02c7a5c02c6a4c02c2a3c02c936c02c735c02c534c017f23802c7c50017f25032c846e32c7c6232c726232c6c6232c636f32c5b6332c526262a3b600ac4b525aa3a605a539600ac383c02c382c02c281c62a326062a22505aa31605aa21505a13060017f05032c3c6292a2a6262a2a5232c316e8aa21625aa215232c2c6232c106f32c086e317f062017f05262a1b701a643505aa1a7012642505a5317002be89c02be07c02bd06c32bed7292a127262a12620a9da501a62a408aa11725aa1162029d95012629408a528725a5286202bd56062a02700a9d2501a622405aa0170029d15012621405a1007032bdd7e32bd57292a0a7262a0a621a61a408aa09725aa096212619408a520725a5206202bc08d02ba88c02b906d02b806c02b605d02b305c02b284d02b084c02b988c02b706c32bc57232b887e02b886e02b585c02b204c32bbe7332bac6232b9a6202b656002b505c02b184c02b345032b6d7e32b657232b507e02b104c32b4c6f32b446e32b3c6332b346232b2d7232b187e32b0c62029ca505a4f851029c26002aea500a6da400a6ba305a4f06102ad05101d0841117904001ce03102ac3510a6ba32028613e0281933120c1325a4e85101de03e01d0033017903202abc6102983600a6b3420285a4e120ba4201cf94201ce0420a8b2500a6aa4002ab232720b23002a693301cd841117704002a383902a18335994831629ba60726825002aaa400a95230029196179750500a9525002911615a8b96002a913c02a613102a51305a4d06101cd0411271a3c629a9600296950726a140629a36002963500a6a340127192c6299b700295b600a69b501176850629926002952507264a400294b506298b7002943607263b501a68a3001cc8312175830029ba601a67a50029ea4002992302174850029b2501a6724019f7a305a4d85101cc0412174040329eb62329e26e32992620299252329316e3290963328b962029315e0290953028b9528a4e0635a4e05301cb8413298b720298b620a633503292a7e0292a6e329d07e029b341628523e6281233720b232028513e0281133120b1320298123029804301dd83e01cb03301770326279a3119f7a3002901515a8b150029792301ca84111760406297c616280342028024201dd14e0176942027f0420a8f2510a8b2500a96a3e0a962390a95a330a952320a7923119f7a30028f151028b150027913111f79305a4c85101ca0410176040599403102921400a691300a689301a0912001c983111758300a8312e0a7e9231a0912201dc82e01c90230175822028f3600a68350720ab40028d13c01c8851117505002903600a67b501a08b40028e95c028c93c01c80511174850628434e6280b43720ab42027d242028e14e027994201dc04e01c784301750420a82b4e0a7e3431a08b42027ca42028d94e027914201db84e01c7043017484221f9140027c13201c68335a8b2500a672401a08230028a94d028792d01c604111740400a8223e0a7da331a08232028a13f028993e028913311f793201db03e01c583301740325a8ac605a8a26021f294021f2a3d5a899505a893600a66b4021f2a4c0286a3c027a96c5a7a95c5a87b5101c5033028515002821405a4c0510284950028393002821403283a5e328315e328295332821528a4b8535a4b8430281360027db500a66340027b96c027713c5a4b061027db50027d2600279960327eb6e327e363327db62327ca62027ca52327b16e3279162027b15e02791528a4a8635a4a8530a65b4021f924c027a96c027613c0a652300a64b4032774623276a6e32761628a4a0635a4a0536a6db60126db501a5fa306a499616a0c1601249951120c150127414c1271141126f9405a4906102490515a74b6c0271b4c6a6d260126d25002611206a48861124885112708416a6cc60126cc500260b406a6c470126c4605a6b370026b36002603406a0ba70120ba606a6bb60126bb50025fa306a4816112481515a6f06d5a6e86c026ab50126734002662311a07a306a479516a0b150123414111f794002641235a448516a68341126734002682515a672506a6a23e6a64a320264a3119f7230124394102639235a438516a638334268b5e4267b5342673521268b4e1267b4312673423268a5e3267a5332672520268a4e0267a4302672429a441536a4414302631238a440535a440430263033124613112091300265b400264a406a0a96012089505a6735019f72306a459516a081501245941120814032664623265b62326526e3264a629a471636a4715312451418a430635a4305332645723263c729a46a726a46a62326207e7242a517207a501a42a411a07a401a6123e1a60a391a602331a5fa321a33a3119f72306a429516a0795012429411207940126113e12609391260133125f932123393111f71305a428515a0785002428410207840023383101f70300a581300258030025c35d025ad6d025aa610259260025945d025ab6d025936c025825002579203257a5ea24215372421439a420536a420430a4fb60024fa60023f9600a4f3700a56b600a49b500a48340024f2700256a600249a500248240023f17001c495001c294002554610a4eb600a49342024824201c4142022a04e01958420a553620a47b500a54b4272073400247a500254a426a0724001c21500253948025314259939400a4e3700a4735001c1950021315c017f0180a46b500246a50021006c0a5184c0a46340024624001c11400a4db600a45b50024da600245a50023e96001c09503a4d3720a4d3620a45350325027e01c0150323c07e023c06e024dc510a44b42024c24e024b2436a0724201bf942022904e02250430194842024dc600a443507206b4001bf150024cb600a43b5001be950023b06c0a4bb4e0a4ab437206b42024ba4e024aa436a06a4201be142022884e022484301940420a434500247c600245c500244b600242b400241a616a07260023e160022804c0245c50024436072063405a3d96002388615a34060324646e3245c623243b620243b529a412636a41253323d962023d952323a86e32380633234062023a85e02380530234052720634002412616a06a60023a06c022704c3242c623a4236e3a40b63a2063620a4235e0a40b537206352324226e3240a639a06262024225e0240a536a06252323d162023d152323986e32378633233862023985e023785302338526a415606a26a4c022685c023ec510a3e342023e2425a2614e5a241435993942022604e022404301938420a3db50023da5059fd86c5a3dc6001fc95c5a2594c59fc86c022584c0a3ba600a3ca3a023b96059fd0600a3b2600a3aa400a3c232023b160023a94059fd86001bd8400a3a23201bd03259fc8600a38c600238b6001bca600a3604c023603c0a38460023836001bc2600a3584c023583c023705c0a3504c0a3735001bb95001bb14202238420a34350023425001ba950023285d0a2f03d0a2b83c022f02d022b82c5a34460023204d023184c0a2e83d0a2b03c5a32d700a3235001ba1500a2d83c022d82c0a31a400a3123221538400a2d14c022d13c5a3089c021e87c5a1e86c0a3004c5a2f46101b99425a2bb510a292600a2a2520a28240022916002281400226060214a0400a29a5a0a27a30022793021490300a27240214984032284623227b6e32272623226963322586202258520a25a400a2547002253700224270022289c022007c021a86c0a1784c021783c022189c021f87c021a06c0a1704c022109c021f07c021986c0a1604c021603c0a2394c022089c021e87c0a1584c021583c021b86c0a1904c021903c3222d720a223823a21b720a21b623221a7232211723220872021ad600a1fb700a1c84c0a1884c021883c321b57e321ad723a1a3720a1a362321a27232199723217d7232173723216a7e321617232158720a0c240020c140020586d01c28310a0b240020b140021503f02120330a0aa50020a95001ff8610a0a250020a15059f8070017f23c0a1283c017f01c0a09b500209a500a0f03c0a0923002091300a08a5002089500a082400208140020b35002083400207a300207151020385d01f003d020834001ff05159f7850320935e3208b53320835232069530206943320305f320105e31fe85331f7852020304f020104e01fe84301f78423207b523a062530a0624332061530206143320285f320085e31fe05331f7052020284f020084e01fe04301f704201ef04d02053590a03a32020393201ed03259f60600a03240020314059f686059f586059f656c59f6c5d0a01130020103059f5c5d09ff35001ff25059f814e01fd86c09fa03c01fa02c09feb5001fea5059f696c01ee95c01fc05c09f983c01f982c59f596c01ee14c01fc85c01fb84c09f903c09fb03c01fb02c09fca3209fba40213f84059f196c09f7a4001f794059f685d01f504d09f302d01f301d59f7b5059f585d01f584d01f483d09f282d09f5a3209f182d01f181d59f546009f4a40213d840213da3d213d94c59f408c01e686c59e685c09f383c59f335159f185d09f024001f0140213a04031ee86201ee85209efa3001ef93031f046231efb6e31ef16331ee06201ee05209ee240213a23d01ed16c213a14c01ec88d01ea88c01e886d01e786c01c385e01e405d01a605c09e203d09df03c01e202d01df02c01ec08d01e988c01e384d09e182d01e181d213f94c01e908c01e686c31ecd7231ec17e213994c31e807e01e806e01e305c09e103c01e102c31ebe7331eac6209ea27231e986e31e906201e4560213914c01e285c09e083c01e082c01a6450598b05c09e503c31e4d7e31e457231e397e213894c31e287e09e003c01e002c31e257231e197e113814c31e087e31df46261de16009de15001dd95009db14061dc14109db14001dc05159db05039dc95e39db95339db15209dc94e09db94309db14231dc85e31db85331db05201dc84e01db84301db04259db15061d0b7009d0b6009dab5059d0a7001d0a6001daa5059c497001c496001d915059d447001d446061d037009d036059c417001c41605995870019586001d805c59d3c6001d3c50218014c09d993c017f819017f01859d347001d346061cfb7009cfb6059cfa7001cfa60217d14c5995070019506001d785c59d8c7c61cf27009cf26009d825059cf17001cf16059c387001c386009d704c59d2c7001d2c6061ceb7009ceb6059cea7001cea6059c317001c316059a587001a586001d505c61ce37009ce36059ce27001ce26059c297001c296059d609c59d587c09d483c61cdb6009d435209c635009d234259cda6001c625001d224259c216001ba95059a506101b805d09ccb4001cca4001c114061cc36009cc35059cc26001cc25059c096001c095031d257291cd37261cd36209cbb5031d127e89c197259c196201c015001cdc6001cc45001cb36009c5b5059bf96059a4861599486001b585d01a905c01cc45061cab6001ca35001c8a6159c626059be96059b706d01b505d31ccc6e31cc46231cab6201cab5231c9a6e31c826331c626201c9a5e01c825301c625289bf16259bf15289b786f89a406359b785f59a405361cac6061c7b5109c5b5001c7a6159c5a6061b486d61a886c01b485d01a885c31ca46239c936e39c736339c5b6209c935e09c735309c5b5231c926e31c726331c5a6201c925e01c725301c5a5289be16259be15289b686f89ab86e89a3863899406259b685f59ab85e59a3853599405259c646059c5b6001c246001c0c5009bfb6009c435201bfa60214a14c59a3061599386001b205d01a605c01c0c5009bf36009c1b4201bf26001bc96159ba96059b386d01b185d31c146e31c0c6239beb6209beb5209c034231bea6201bea5231bd96e31bc16331ba96201bd95e01bc15301ba95289b406f89a286359b405f59a285301bd16c214994c59b306d01b105d09bd26009bb14c59bac60215394c09b993d01b8c5009b635001b625001b295059ad07c018985059b847001b846061b5b7009b5b6059b5a7001b5a6059b217001b21605989070018906059b857009b7b7009b536001b7a7001b526001b417001b196031b8d7e31b857239b737209b736231b727201b726231b397201b396259b5d7009b4b6001b116059b087c018886031b657e31b5d7231b547231b4b7231b317201b316231b087e89a207201b086e59a206259b257009b3360794894c59b007c018806031b2d7e31b257231b1c7239b137209b136231b1272214794c31b007e89a187201b006e59a186201ad56859ad47c61b0a7009b0a5059b097059b007059acc700189c5c09af26809aaa5001aa95001a785059acd6d09ada5a09aa24001aa14001a704059acd7c018956c09ac27009a9a6001ac17001a996001a807001a686059acc6d61a926009a925059a916001a915059a606001a605059a94600188c5d09a8a5031aac6f31aa46e31a9c6331a946231a8a6259a6460018845d31a7c6f31a746e31a6c6331a646201a557009a4c7001a4b7001a327001a1170018916c099984c019983c09a447001a437001a2a7001a089c099904c019903c01a217c018896c019f89c019d87c099884c794825c01a197c018816c019f09c019d07c099784c019783c018956009a2370019e89c099703c019702c599e18c619694c599693c019e09c099684c019683c099a84c019a83c31a0c7209a0382399fb72099fb62319fa72319f172319e87e319e072099db70599c89c099b84c099604c019603c019606c3199d7231994723198b72319827e3197972319707e3196872018505c0994b600995b520194a600193960019288d018e06d018905d098783d098403c018782d018402c019188d018f08c018d86d018c06c018885d098703d098383c019108d018e88c018d06d018b06c018805d098683d018682d3192d7209923823991b720991b623191a723191172318c87e018c86e098603c018602c3190e7b3190673098fa72398f262098f252318f162318e8620189560098db70098583c018582c098c260098ba52598a88c098a03c3189d7e31895723988b720988b623188a723188172098503c018502c3187d7231873723186972318587e31844623183a62318316e797936021793501182b406179260097925059668610166851018184d598247c017fc5c7978b702178b602181b506178a700978a600981a505978970017896059470700147060017a850598136d5980b6c017ab4d017f34c218004c098003c7978360217835061782600978250597816001781505966061596586001660510165850017d84d017a04c7977c702177c606177b700977b605977a700177a60017a95c597e89c597e07c217d04c097d03c597c88d597c08c597b86d597b06c217983d097982d117735011793422174340017725009742405965051016d04d717635011763406175241097424001751515974150616c85d016c84d31763523975a5e3974a5339742520975a4e0974a430974242317595e31749533174152017594e01749430174142896f85f8964853596f84f59648431175a3011754601174c506974350117434059742505970c70015345c2172b68216eb500972a68096ea50016e950016b07c013d0505970d6d217135a216e340097125a096e240016e140016c06d596786c0153041013c8405970d7c0152d6c596c46c2170370216db600970270096da600170170016d9605963870013c0605970c6d796d360216d350616d260096d250596d160016d1505952861593b8600152851013b850596d460015245d116fb60216cb50096ca50596b86d0152051316ec6f316e46e316dc63316d462416cb62116cb52316ca62316b86f8964063016b85f5964053596c568796bb70216bb50616ba70096ba50596b970595187001518505951d6d596b45a0167c585967b6c0151b4d0168d6d0168b615967360013d34d013cb4c596745d0168c6d596746c013c45d013bc5c596735d21654602166c5209653600966b52016526001631610162960014715e015295d013b95c016188d015b06d015285d215004d214a04c095003d094a03c015002d014a02c1164c60016416d015215d016088d015d88c015a86d015906c015205d214f84d214984c094f83d094983c0152d60216447009643705951170015195c015d09c214884c094883c014882c595156d013bc50016008d015c88c015184d214e83d094e82d014e81d595127c015126c595c18c015696c794815c614814c594813c015c09c595687c214805c094804c014803c595f97d595b97c595116d595a15d014015c794e14d614e13d594e12d015f88d015b88c015a06d594006c015105d214e04d094e03d014e02d3161d7221614825160c722160c6209613823960b720960b623160a72316017e315f972015095d013b15c315987e3158072015986e0158062015085d214d84d214d04c094d83d094d03c014d82d014d02c315f67b315ee73215e372515db62215db52095e272395da62095da52315d962315d06f315c86e315c063315b8620152d60215ac70095ab70013a95c5954870214c84c094c83c014c82c5954d6d21593602158b5209592600958a5259568615940060595497c214c15c094c14c014c13c215605c095604c595588d595508c595486d215404d215384c095403d095383c315357e3152d7251524722152462395237209523623152272315197e3151172214b84d214784c094b83d094783c014b82d014782c3150572414fc72114fc62314fb72314f27e314e97e314e172014b95d013895c314c87e314c072014785c114b04d114a84c314a4624149b621149b523149a62314916e314886f3148063014587d014385d013b84d213a03d093a02d013a01d3146e733145c6221453720945272314286f314206e3141862014285f014205e0141852013b04d213983d093982d013981d3144d6b3144563013bc50593e060013a84d213903d093902d013901d593e45d593e16c213f84c093f83c593f07d593e87c593e05d213d83d093d82d313d46f313cc6e313c463313bc62313a86f213883d093882d013881d313a462313906f113803d793335121333411903a3219029327932c612132c5119003421936a4e1935a4318fa242110014200ff930011f928113684e113584310fa042091f83c7932361213235161312600931250091fa4010ff0327931c712131c61190234210fea42593487d593407c19008421130c5110e3142111f04e1117043109f842113046118f734218f524210e294200e2130111e84e1116843109f042212645170e1342711e24e7116243709ea4210e114200da130111e04e1116043109e842012e023712d461112cc5170dfb4210df242111514200fb81c712c571112c56170dec527114b5210dea5200d92401114952111385218d9b500929a610926260092d24e092ca49092c243810c242190ba41188f24010d995000d893001298610126060790c042110b841108f040112ab4118f4a3218f393210d803218dca32191c93e1913133189b13210d783200d70201129d6170e0c52711db5e7115b53709e35210d6a5200d5a401111952112905e110c05218dc452191c35e1912b53189ab5210d625200d52401111152112885e110b852012804c10d494200d41301110842088f83018dbb42191ba4e1912243189a24210d394200d3130112584f112404e1122843108f042012503d5925c61592536010d294200d11301122042088c030592435118f1932088c12d10d20325922c6118f334210d1a42088c13c592106d010e06c590e05c18f1042011e351011bb41011913e10d0832011bb50011b16c011793c10cf840311cb6e311c363311bb62311996e011995e10cf0400117a4110d002231194623118a6e31182633117a620116461011245118f0b4210cea420110142010f86c010804e010604318e8042011246080e035010ce2500111970110b140010c070709b840311347e3112c73311247228db35010cda5031111720111162310e87e310b872010e86e010b862010785c18f034210cd242110b142088f93c010e06c010684e18e7842311057218efb40410d97e410b172110d96e110b162088213c310d87e310b072010d86e010b062208204c18ef23210cc93270de34210cc242709b8423108572310737e10cb940310687220820403106682310508e60e326008e32500903a3858e316000e315058be061589f86000be051009f85060e2a7008e2a60090025018cb240090223218c923058e297000e2960010015010cb14010c913058bd871589f07000bd861009f06000fd85c00fb05100fa050007b84120598400078031005683058f736100f735160e226008e225008cb23210c913258bd06100bd051008103e007b033005983258fe36c00fbb4c58f6a6100f6a5108ca92200ca82258f646100f645108ca34200ca242007a94208fc03c58f5c7100f5c6160e1b7008e1b6008c9b4258e1a7000e1a6000c9a42007a142007804258f536100f535108c923200c913258f986d58f906c005683260e126008f725208d3a5018c8a4008f0a321899a3058e116000d395010c894000f0932109993058bc861589e86000ab851008f0500077841205604000ee83e00ec03900ea03300e8032005f031004583008f4a5808dca4018c723000dc94010c713000ba041009b0400077031205483060e0a7008dc26018c6a5008f024060de23058e097000dc16010c695000f014058de130589e070009a860205405000ee04c00e7840589b83060dba6008dba5018c624008f3232188ea3058db96000db95010c6140108e93058b9861589a06000b9851009a05000768412053840005b831004283030f0d7230f037290e027260e026208db25018c5a4030ef17e88de17258de16288bc07358bc06300b9051007604130eed7230ee37230eda7e00eaa3c30ec57290ddb7260ddb6288dda7258dda6288bb97258bb96230eb87e08eb03c30ea68290dd38260dd37208dab6018c535088dd28258dd27200daa6010c525088bb18258bb17230e908e30e857230e7b7230e607f30e587e889b872589b86200e135100dbb4100da25008d324008c8a3200d093e00ce933109993258b8851007e83e0075833005603200dbb5060d9a6000d8a5008c8240709923000d696158d396000cc131108e93058b786100750411055840585e83130dcb6e30dc36330dbb6230d9a6200d9a5208c7a401898a3030d796e30d616330d396200d795e00d615300d395288b806358b80530074841105504060d9b5160d5a4108d324060cfa3e60ce233709923200d595158d315000cf93e00ce1331099132007e03e0074033005583230d8b5338d725e38d525338d325208d724e08d524308d324208cf23e08cda331898a3230d715e30d515330d315200d714e00d514300d314200cf13e00cd933109893288b705358b7043007d83e0073833005503208c7122007d02e0073023005482208c6b4200cd24200cc142007c84e0072843005404258d3b5158d325008c6232108e932007c03e0072033005383230d0c6230d026e30cf96288b686358b685330ced7230ce37208c5b4030cd27230cc97e30cc17288b607358b606368c8b6010c8b5010cb34210c634058c8a6000c8a5000c624000c4a3068b5961689996010b5951109995010ca94e10ca14910c994310c914210ab141108e94058b5861589986000b5851009985000ab041008e84030c8c6230c836230c726e30c6a6330c6262189823098bf16e98b5163989916268bf15e68b5153689915210b4941109894088b406358b4053b8c4d63b0c4c6330c4b53d8bea6ed8b3a63d898262a0bea5ea0b3a53a09825270bea4e70b3a43709824218bea3e18b3a331898232d0be96ed0b3963d09816298be95e98b3953989815268be94e68b3943689814210be93e10b39331098132c0be86ec0b3863c09806288be85e88b3853889805258be84e58b3843589804200be83e00b3833009803200c325100c024108bf92200bf82200c234800c024808bf13000bf03030c236230c1a6f30c126e30c0a6330c026230bfb6e30bf26298b306368b305300bcc6100b9c5108b8b6008bd35208b5b4200b8a6000b5a4200b2160007194200a804e00a5843005f04200b9c6008b837008b535008bc3427097b4000b827000b52506897a4058b19700071150585e14000ae87158ab87000a2041005b84030ba47e30b9c7238b7b7208b7b6208b4b5008b934230b7a7200b7a6200b4a5030b197200b1962007095030b007e30ae07330ab87200b006e00ae06300ab86208b43426897a42007014200af86c00a704e00a5043005e84230b5d7230b547230b437230b327e30b2a739897a726897a6230b117200b116230af07e30ad87330ab07200af06e00ad86300ab06200a684c58b1c6108b1342009115c58a614e58a4943585e142589106c00a604e00a4843005e04208afa6008af2325891060006f83208adc52006f25200a415200a205208ac84d08ac04c58abc6108ab342006e942005b84208a903d08a883c30a857230a7b7e38a727208a726208a6a4030a717230a6072204604030a5e8238a548208a547230a538230a4a8230a418230a288e30a208208a084d08a004c009eb51009a3410899a320099932009705d008b83f008903e00870330045832009a350089924000991400093061588f060008783c00838310042830309b36e309ab63309a3620898a400098940309606f309406e3092863308f062009605f009405e0092853008f052008b04d3099c6230993623097963309586f309386e3092063308e862009585f009385e0092053008e852008a03d0895a32588e0600086832588e45d0087a4108939220892342588e16c008994e00861420083842089003d088f83c588f351088ea32588e05d0042832088c02d308bd72308ab7e088a2403089872204184030894623088a6f308826e3087a622041a3d3087572308697e3086172204194c308487f308407e3083872006605c088283d088203c5880a6c0080a5c007f24c607e960087e9500881142087c140587e860007e850007c0403080c62308036e307fb63307f362307ec62307e162307d06e307c863307c0625877c700077c600076c506075b700875b60087b35208723505875a700075a60007225058719700071960006e9505865871585f0700065861005f060006d85d006805c0061051005b8503077d72307747e3076c72907537260753620874b500876342887527258752620074a50887117258711620070950886d07f8865073586d06f5865063006c85d3075d7230754723074372307327e3072a73307227288701725870162886c07f886787e8864873885e872586c06f586786e5864863585e862006b85d006705c3071d723071472387037208703623070272306f97e306f173306e972204614c886b07f886687e8864073885e072586b06f586686e5864063585e062006a85d006605c306e58e306dd820060d6d306d482386c382086c372086bb60306c282306b182306a08e886388258638720060861005b0603069c7f306947e3068c733068472005b45d3867a720867a620867250306797230668723065e8230655823864c820864c723064b823064282306398e3063182006096d005b16c306188e3061082086004d085f84c305f572385eb72085eb62305ea72305e172305c87f305c07e305b872085a83d085a03c785636020563502059b422053b40605626008562500859a420853a40585616000561500053940584d0615845860004d0510045850005184d004d84c0047841004284030564624055b621055b5210553403055a62305496e30541633053962885106f884c863585105f584c853005084d305347f3052c7e30524733051c72004745d505137220513622050b50385127208512620850a503051172305007f304f87e884c073884b872584c063584b86200470510042050304f36f304eb6e304e363304db62004234d304d572504cc72204cc62384cb72084cb62304ca72304c17f304b97e304b173304a972004715d004215c304907f304887e30480733047872204684d204604c084683d084603c3045c62304406f304386e30430633042862204183d084182d783f351203f341603f251083f241182fa33104103e783eb61203eb511040b41603ea61083ea51182f233102e932002e922104003e103f833102c832002c822103e351103f349103eb432039341003e2510839241182c23310279320027922103703e10348331019832003702e00348230019822703cc61103cc517027342603b25108392507036a4e7034243701924210271420026130003b0615839060103684e10340431019042603d82e603102200310210016020303cc631826b42383ba6e383aa633839262083ba5e083aa530839252183624e1833a431818a4210269420025930303b86e303a8633039062003b85e003a8530039052103604e10338431018842103c249103ba31182b92310250220025012103b461103ac51182b3431024a420024a3210331420033132103a04e103984310310420031032683935110393415839251182aa3310241320024122103883f103803e10378331016032001602230374623036b63303596e10238323034d723034473182a34210232423033172303207e303187330310721828042582c361002c351002ab416027a600827a50082ea4208242400822a325827960002795000241400022932581f0615819860001f0510019850001b0410016040001403e0012833000e832302c572302bb7e302b373302ab72902727260272620826a501822240082a232181823088271725827162002695010221401018130882087e881e8738819072582086e581e8635819062001e05100188500012041200e040000f031000c0303027c62302736330262620822232302516e302496330241621018132881d863581d853001303e0011833000e032b822e73b022d733022c63d022372982236268223521022342c02227288222625822252d01f97ed01d173d018172981f96e981d1639818162681f95e681d1536818152101f94e101d1431018142c01f87ec01d073c018072881f86e881d0638818062581f85e581d0535818052001f84e001d0430018042302136e3020a63081f922301f572301ec73381db72081db62081d342301da72301c9720011142301c07e301b873301b072000f0423019c6230193630818232301786f301706e30168633016062000c032b814673b0145733014463c013a7e8813a6e5813a5ec813172901316260131520813142c01307288130625813052b812f83b012e833012d73c01248288124725812462c811b829011b726011b620811b52c011a828811a725811a62c01118288111725811162c01088fc01008ec00f883c00f082881087f881007e880f873880f072581086f581006e580f863580f062b80ee73b00ed73300ec63e00e372a80e362780e352200e342c80e272900e262600e252080e242c00e172880e162580e152c00d87fc00d07ec00c873c00c072880d86f880d06e880c863880c062580d85f580d05e580c853580c052780aa51200aa41200ba39200b2332008231600a951080a941080b939080b13308081311806923580a851000a841000803110068230006813300ac62400a363100a3531009b41300a263180623310059320005922300906e30088633008062100783e100703310038320003822b806e73b006d733006c63c00637388063635806353c805a729005a626005a520805a420805232c00597288059625805952c00487ec004073c003872880486e88040638803862580485e58040535803852b801d63b001c633001b53e001263a80125378012432001233c8011639001153600114308011331800923c001063880105358010431000823 16 4 19 6 11 12 5
def S_y := stOf M_7 N_7 128 13 2335 12 23 D_y
def V_y := dagMoves ([([s56],pX 0xf74688,pX 0xf74688),U_e,([s46,s56],pX 0xf66688,pX 0xf35688),([s45,s56],pX 0xf35688,pX 0xf66688),([s46],pX 0xf2e688,pX 0xf2e688),U_3,([s12,s56],pX 0xf74650,pX 0xf74650),U_b,([s12,s46,s56],pX 0xf66650,pX 0xf35650),([s12,s45,s56],pX 0xf35650,pX 0xf66650),U_1,([s01,s23,s56],pX 0xf744c1,pX 0xf744c1),U_7,([s01,s23,s46,s56],pX 0xf664c1,pX 0xf354c1),([s01,s23,s45,s56],pX 0xf354c1,pX 0xf664c1),([s01,s23,s46],pX 0xf2e4c1,pX 0xf2e4c1),U_4,([s02,s12,s23,s56],pX 0xf742c2,pX 0xf74419),U_9,([s02,s12,s23,s46,s56],pX 0xf662c2,pX 0xf35419),([s02,s12,s23,s45,s56],pX 0xf352c2,pX 0xf66419),U_0,U_2,U_5,([s03,s56],pX 0xf7408b,pX 0xf7408b),U_a,([s03,s46,s56],pX 0xf6608b,pX 0xf3508b),([s03,s45,s56],pX 0xf3508b,pX 0xf6608b)] : List (DagMoveRecord 256))
theorem A_y : MvOK M_7 G_y V_y := dM (by decide +kernel)
def Q_y (c : Array Bound) : Nat → List Bound := palB c 0x25a9680096a5a0000096a5a96a5a9680000000000000025a0000000000000000025a0000000000000000000096a5a96a5a00000000000000096a4c96a5a0025a00000000000024c92c00000000000000000000000025a966599664b92c0000000000009640096400002599640092c00000000025992e4a00000928000000000000000009280000000002599665996400964000025996658962589625800258000000000096000000009624a96000960009625896000924009600000258960000019995e5795e5792a570024992649925980000095c000024995e48002489200095c0095c00001e195e5795e5795e4895c0095c0095c0095c0087a5700000000000024891e5778a4787e1f91e4791de187a1e87a1e95e468761d8761d74a1c8721b86e578721b86de07821995e5795e5795e5795e4695e5786a4691a5795a5686a4695a569161a95a4595a1a95a5695a4577e5695a4566218769d18664591219855de95a448621885a1886244911df85e4485e4390e5690e5684a1790dde90a5595655956439565595642002559564290a5590a55956559064290a169524190654950b585a5495215391819524195155452549524195254856409025495254951dd90215952548525484e54952549524090214902547764090240952549500085240952549525495000000000023f94e538fe1494ddc84e108fe3f8fe3f7723f2823e84e538fa3e0025394e5394e3e8fa5384e3e94e538f63d8f63d8f65394e5394e538f6538f40094e52002520000000000000000023c84a3c94a528f23c8f25294a528f25294a1284a118ee3b8ee528455c2d5db76e3b8ee3b44e3a8ea5294a5294800948008e9db8ea117563a8ea3a76e115561044a527665294a3a842398e6528e639842399463994651946510025194400946398e651944b0946518e5da944009440075a518e56283ddb8e63976a3894651942389425094000942508e2509423800237942378ddd98de3794000000009425083e509420e3f25094000942508de4f83e378de377664f8dc008da368da35000000020d8da0e8d64f0024f0000093e4f93e4f93c00000000016583a358d635762358d54f8359765e0d7617d93ccd0aa3493e4f000008360d8d24f2be4f8d20d2dd838d2348d24f93e4f0024f8d24f93e4f93caf93e0c51dd78ce4f8c23375e3393e4f0023393e0c002338ccfc002330023393c008ca4f93c000024f0024f0000093e3293e328ca4f8ca0c74e3293e4f0024f93c00832310024f93c0000000002328c8000024e8c60c75e318c64e00000000000023193a4e93a4e82e4e8c5d693a310000093a4e75a3193a4e93800000000000082e308c23082e0a8bdd65e5617520a8c20a811d582a0a829d5829968262f8bdd4751d4751d4740f5826098262f82209821d38224e939d38222f81a078be4e81e0774a4e81a06819828ba2e8b9d281a0681a068b9d281a068ba058b5d173a2d8b62d8162d8162b8ae2c6057b4e9d15f204811d08122b812038b24e80e0373e2c80a4e93a4e15dd0540c08b0ba739cf6010573e033024e39e028099561a0244601159ce809948b1ce8b2028ae02736027364e80a0280601736014e1cd735fe732008016458d105fd0f9362c8b20058a0072e2b8acc0935ff8ae2b7fe4d8adcc70dcc731ff9362a729955f9ff0156150d916410e4d8ae721c9651c972dfe8adcb4e95a5f56a7f9fd3c1cb639c92b5937299372939580ee57d5f4782938028649c84359257970574ed7255a3e16a644ac7f96e714fc8adc75f0cd720cd71dc771dc77f5c6430277f5355ecab5ea4d71942625906e91e2f5c65d5fb71579444557098f7f55c7158f2a95b42d89711327f62a7115a7f1c4935fc7115b099433a1c370d348a9c3705777f1592a52d7ed05151653a4a809578429c2425c24cd58560245dd57560ea709295d9564c9326ecb7704234222a7ee4d7edc07edfb7e9c18a58d6f98d7e8cf489c07e9be7e9f96fdc05a5f97e64d8a62a6fe29415bd6cdbd555bf29d756f9bc4c5bb381f88a62914d8e60d1d555bc41c52299bd41974390e45517a415bc2942e088a48a6296edb84f5f86e6293e9764158c8a5f86e9f78a05128e286e9b75ddf78a1f77d8fa54df74b9f67ddf7421786de2889d68609b9635b96e52b4ad76590b98a12a2c1f489e278a0e37da278a1f67d9f689e276e1f62c227935f189e276e1f5936277d64d89df47d1f56d9f47d1f489e266ddf37d1b67d1f4898a2630214a9f45ccb938020284a027c3a7d1f1899f17c56054226898d9366268950427903896258958b40a25895f37cdf37ce4d549037ce25895514098a6d9f37cdf3896257c9a562db56d5b5891b5896257c9b4275f236517896252c24d45d8a629b489625935f2935f1935f293624891b45417353db37c5786c5257c5b3335f06ca2493224891235c9b26254e374ed379b27c1f06c1346c5ef3795c539b0530da7bc93534db5b9743354e334cd7bc9c0ddb16c1ee930de88c1f4c54c26d1a2681e14099365af4bd2f7ba2413dee88caf52daf35ded47d496bded6b8af6b9ed6b8b788e237b5ed515ec7b0d87acbe6b5eb261ec7ad716b4b45222388cb0888b0588b63551d475ad2d5eb8891c2bdad6b5eb6b1eb519e86b1ea889ea7aa227a9ab62222889ea6a6227a5e925c4e349e97a1e97a2226a51988571405197a2216ad4679dac528e77a1a98864c6ad88931aa6aa216a9e76a9e7134fc6a24c2c9a8885a91b49642d00884b2884b2884b2930952dc945c8933b4ff460cd3341d8854b6a22124a2179da8245a86a1492dcb7521496a24c930af2bcaf932212bcaf881a651cfe3f5a8882202be4c8822079e2079de73f1a832da751e4c2c9a769de769d469322088220931e68814a8822069e2078e20881e09322079a20931e3881e679a2093220799a769da764e2079a4c795a651de545d172be2078d17619a6699a6699862bda668a202be202bde5932207964c87e1b695a53ed45511545f95d3e8f90116150da53204c691a4691701a1a2568f8791a32e1873356d685775098761c4b5a580508f768cf73d97b329593d5a351145500f04a96f79586504b3515a350141761a35b12c3d0904a9a25bde35b9324fc4a4a13e4081c685a02d56d4f52030d6c4f16c40a1f4f151790c64a4f54e16b5acc36859d2ccc13053b785244ec0306d164e8ba681a03e52323c1a064494b61f414f36808e300c01204767cbe2f939654b5508b523556230bf67de47913867cc05fd5b4e018018463c8f14dd374dd9e2f94c30130790bd1148b4d8f04a88a5a9923bd6a5a4442e48905cee2211e454ed3b13e2e4c4334cd21c86674c210c85615353ad162f53533d212104220d5b2fd5a67c822dcb7058814d10a4ccb8200413a9323a5e3774ba6799e6799e6799b47cdb2bce81fd36101315a584674b939d853983f0f8e5395311f83d1f47c1ecbb390150082e4c0b95a0bb4812f3e92e3e9610507a4b4793e505788c64b1686712b2e57659d3f4a47838d672e4e2671663843c04d2a78ddc45d2b61129380011dc3b1d8ce0e99c774b5541dd45d26365281d52766d201d19b598f649d990e4af45de24b12954cbb6092677517774736591745c3858c724a117669662e8c22c5dd668ba2f4cf2d5dd5b525490df2dcf3490b637923375222d965370db3687148518334370481104036365200d4342dcaf2d8d72d11f0ccaf364d82bcaf35ccc478d6354d4474b546d1c468591c11b4691a668d31bcd22d4b54646e4e4d15b9df0c8d02c8d003c6d2c86c33cce460cd038af034b71606b330af2bcaf2bcaf2bc5832d0b2ca1b2bcca2bcfc0315e1a8ca669572bd172bcca2bd1c2bcca788c102d16324b31a4c87786831cb12c067198b319464458f70c4b231cb92cd3e318631880a02588314c42c4c330061309982dc08304c02f86001cbf77d92018be2f4ec454cf2c0b017cbd2c05e2dcb82bcba3614d2bc5d0c02f2f0bb0b8b1170ba2c4b916c2d168b8599170b0af2c5170b0b72c4b02dcb62d02b2bcaf164b5160b42bcaf2bcaf2c8b32c8c82c18a2ccb2548b1300c02c0af4dcb12c1332bcaf2c8b02bcaf 0x4ff0e7e913ec89f244f7227a913cc89e244ef2276913ac89d244e722729138c89c244df226e9136c89b244d7226a9134c89a244cf22669132c899244c722629130c898244bf225e912ec897244b7225a912cc896244af2256912ac895244a722529128c8942449f224e9126c89324497224a9124c8922448f22469122c8912448722429120c8902447f223e911ec88f24477223a911cc88e2446f2236911ac88d2446722329118c88c2445f222e9116c88b24457222a9114c88a2444f22269112c8892444722229110c8882443f221e910ec88724437221a910cc8862442f2216910ac8852442722129108c8842441f220e9106c88324417220a9104c8822440f22069102c8812440722029100c880243ff21fe90fec87f243f721fa90fcc87e243ef21f690fac87d243e721f290f8c87c243df21ee90f6c87b243d721ea90f4c87a243cf21e690f2c879243c721e290f0c878243bf21de90eec877243b721da90ecc876243af21d690eac875243a721d290e8c8742439f21ce90e6c8732439721ca90e4c8722438f21c690e2c8712438721c290e0c8702437f21be90dec86f2437721ba90dcc86e2436f21b690dac86d2436721b290d8c86c2435f21ae90d6c86b2435721aa90d4c86a2434f21a690d2c8692434721a290d0c8682433f219e90cec86724337219a90ccc8662432f219690cac86524327219290c8c8642431f218e90c6c86324317218a90c4c8622430f218690c2c86124307218290c0c860242ff217e90bec85f242f7217a90bcc85e242ef217690bac85d242e7217290b8c85c242df216e90b6c85b242d7216a90b4c85a242cf216690b2c859242c7216290b0c858242bf215e90aec857242b7215a90acc856242af215690aac855242a7215290a8c8542429f214e90a6c85324297214a90a4c8522428f214690a2c85124287214290a0c8502427f213e909ec84f24277213a909cc84e2426f2136909ac84d2426721329098c84c2425f212e9096c84b24257212a9094c84a2424f21269092c8492424721229090c8482423f211e908ec84724237211a908cc8462422f2116908ac8452422721129088c8442421f210e9086c84324217210a9084c8422420f21069082c8412420721029080c840241ff20fe907ec83f241f720fa907cc83e241ef20f6907ac83d241e720f29078c83c241df20ee9076c83b241d720ea9074c83a241cf20e69072c839241c720e29070c838241bf20de906ec837241b720da906cc836241af20d6906ac835241a6e4d2526899340499de4cdd2665932e4994e4c952641931c498be4c4d261d930a4982e4c0525f992f84979e4bbd25d592e64970e4b7525b192d44967e4b2d258d92c2495ee4ae5256992b04955e4a9d2545929e494ce4a552521928c4943e4a0d24fd927a493ae49c524d992684931e497d24b592564928e493524919244491fe48ed246d92324916e48a524499220490de485d2425920e4904e4815240191fc48fbe47cd23dd91ea48f2e478523b991d848e9e473d239591c5d0e0686ef436da1b1d0d66869f4345a19dd0cc6864f431da189d0c2685ff42f5a175d0b8685af42cda161d0ae6855f42a5a14dd0a46850f427da139d09a684bf4255a125d0906846f422da111d0866841f4205a0fdd07c683cf41dda0e9d0722c37b61b2b0d3d8672c3236186b0bdd85c2c2cb615ab0a7d8512c273612eb091d8462c21b6102b07bd83b2c1c360d6b065d8302c16b60aab04fd8252c113607eb039d81a2c0bb6052b023d80f2c0618024c00c60033000180000 0xd0036434c11c06043c16043590801400581c210308b4d02460d104074c45f0c22511820c700f60728e24400101b4c40470d12020d37c14402113e10834c00c215f10168018400e0432891035023890012411000ce59554d3c45804c769359518261001108a10b04e08b18100778468335e45010206108c19044f08f4c64246033e418335b45950d00540304a5196110c200e4592444031c129024100708361035924e0c20c91cf39405750140709a5d308f1037c16d309968440030340e6521030894843c80404432035950400841032a10811c01c368b4c13062c101b4436533c44df5030405876934430401c45950406931d654d0d70010043c22485d46024d03dd10e10e5d46071820870c438a0403a42441c184a2990407c31021d34112543c05194c10a01c30d94421da2042420c01c164f25d0c13ca38711441738f0011025d34433c738220324404024400345928108345a3c40400971443c005a2171142418c222044d0012992e008160f01960720464f3823ce75304071061b0813c301f3d11814cc6076416da10d2873476d904915702275c38308b64620704f0e461044818e0836193891c13c08d10050cd1c445655c0dd08e38c6522112435950da4ca2004cc2c169f50569324f4440035954c700305a5c09d02183c91d85008c108f4c21d83e20010573900d908f6036505c408e7493d81c60811827d30ce2846052471003d00c55c05184092504c70012992832471020530d70482808476480211ca0430013dd8d30877404202c14cf3c27c14d02431c425438101d7412940d90901020d401c39d4460c18021cf3d92541c36106494c13c818268b1c951905708700f74e0ca25d0143c16176101da1820170802411d11032040c229945344310a65f08f1020d43c890948351104910088320e0113da09110024e2013c81190404430c91212870801da19304a20064335a10f0013c01c14d10da11a6405c80532426190c128710124050f74e0cf05a24d60510d28888600e11002381c05d6830016ca1992de48291840901440938c0477581c04d038308c10359520012300944f04345c6824c700105b65350d2075956934430400892007863440d06076413c221808478040f4c83978870406446212413c778f4447c80903c91592880106100d728914778f21310304a3ce4c05c10ca3c33486932812a17c264004f10744d48204a3c30a318074e39d0200c42c22d90423003d07c03d018280b88261b4c90471080c27c13d301105924312380b28308119b1572445030408ca20070374e38228f3066430432c41c901410374e4a008b30265b38a1033434464dc0478890876103c42600474420ce70818068204750724165840f0a339d2000570c23db38904720d01708705a31e5074910c46932043ca44304d2443101cf45209d2881037072121110430d24495080402881c044f04305120f0c02654432131c26811c26530cc05a50a20101915734f04444301a3d31c044305a5953480190571cd79b24205801b04f2542c21c96004013d30011a30883974091011823c74876440c100920424a44305364e7495030400c731019908f44309a2440470e40141d80575d43c744305a9175122860100c64df2c90445950e26530443811de6d025d6418cb0802454862dd4c10a345c0df3413dd3c80d90812a164941b3c300e64d2d81c90903cd24408b1db88602048274e0c08d14090475021d340e3436195d44016c72489460800574804226da3c32510d32c768160b10c2025d08c05c478165330040309928f7147473403a370e81d44304070f38a10904740264e29e60d24661034020405988d7ca20091060a7921111037d340d2427c864608c2532c63d04890017987d30c100f44a60610904244160f3072431906040c101b6826ca1d94443c130740901488908751100164e6072400c564189b21f3c47c268c2400435052584032c20a34cf0d074e4da8991c13c220040c10f0474d02c90880570d74c60922c71c309d2003a34043c608300e1107023090472873860813c02580c23c705a6512860c200510d1c069320a25b3403ca20159510034804a1cd1830890581de38909906105334701928f05348f0191c441b5081c424202279b4cf0421132ca0c108f65f79b0c108f5103cd0640030982c444119b0d169948d0467910db04a1993112420c00591094502063830585103c70c909851b2090011d824834141739e50724304464b10300904720e0911000432522994c30018486944c12830e27d244800e9a922824100389f4542030401e03c944300101654d2480440934470dc00149f4d12402100583cc0834092e27864840d835f7932003d04de28910804278f40a20904204f1843822994cc0c22480574d128e2090476585092010970d038a78444819e44c2020d038278920101938d2073c10ca24302134804a08d2501c32c400f4032480426d11060c900124844628304028d20705319b19c44c08374e65a4c828904750818464224791819008f64951961022410919840810904774c2ce00904720a18408074e64d1c218804a08e3481c00575db60220904028d2040091c11d030224100365244e20a10335e6c804f0c40142124410ca0924472410c00141823c41c90d244804050908c2c40c90404d12876800c15dd64e2880400113c81012836513c81c00ca0da6532002811e24490c80421d724834f0400cc1022402102ca08304920018230b1c904038c2121030013c609164304044a18408b2416da4cd00f20a44f34a0402090d834600224589e69828808b0c248f18c04a44c10a0c004f20e10644304089e6982026c66106cf0c12441841d80012431c41822400c15076102410c43871880090576106cf0090575101c800905730b2970c024189b64920101a1910ce4820016910c424800181c2436930016932471010c038a48d2402106143070840c964904d7884047de4d07433c23d024800d28150c20d24004f6141cd24100f34a18e0810c45070cd20124434049104829969310334804a3831022480407de4d03433c264d18368204a3482541c42c220e1820c900178910220100f6d235168304618448d4430402071822400c520608324005930408724004350608724304030908819138369320608328144f2060812473470862012441840c238129949130908f0c45952120404432124442800434910842400c148e09d44004365244228100349120e00904789f20e2410c071148c2410031823c724100349120700328175244800a04720710a2400c130b1ca0c900144f28804901949124d2030442d24420c90400d244608904049130310108f0910c92013c071125a20300144f0cd24804030260324811010b2423480403863402480811c610324804240b1830813c74073cb2480424c60c20523c740c0c90812046100c93480440c42403482810d14d908120a69364334804a3031022480403070862430011824470490035081c42410032060832890470d118220124021244424100321949128100320764a2410034520c220124040c08920d04430408920d0402060872410031830893480404910cd24804048d10388b0803a281f50e3430458a07dc05400e75f78c24400804f28611124b6c109840e2832012447de4d034044310a1c60992400432821d94c90c004c2c60890c101930b1825072410141c46100c904044d08e2880c11124460840c900110238c18804044309919120e0016585036c82415d53481c60802412880924440010d24481820c005944c0871032400513c60870c904081c4912440c101a30a1c424300189f6d950f10005b4420460c90055952480910c015244b0c210904049114334920100981c0d24540400c610e1c82410943481cf2410c428340230124810f1034c244804a4911936820592983460cb24008574d8922c20c039e3881020c12994d23401c164a3c930b2043c30423cc1c44092010860c210c2480012910de4c92010913ca1d32480423582c64430491184503c320124460b2440d10466ce2892060811034441c21802410d90912872410030864cb1c32400524460872410c05111c46010090d96102042410032881830800491d10861032002410912860c920101950300d20905761440d2002415c60c23481c900118308f34824005244289324304069349120a0dd05c30a1da2430016994c828900305b64f3492000444910c210824005c24831244304044f24d2031010181822c920134434861440724b09024c2c43c804240f18430920108c2c710204841718408c24d0080460cf1ce2480423c60ca1c804908e29e0c904d20478e34420304a6503cc0c424804244f2834c90480881c61022400432060940c42411c61020c93480011822833480402484912872410c04910c434920101840a18230b04911a4cf1840924412912881034cb24109138d20678a0c111118424708e0010d12c22461dd38101850a1c46c02410cf3070866510c005420711b3c90010e070a1da4c90c005244c2c60c224110e29e89324134810e10c18234100920a11918e20324109840e28334804911851034700824311840a0d434804911a65334900828304e34a7820c90481227dc50d04300e74f28210330900804f2912130cb24108b18461b4432410081c61023890010c630274e1c90400cc2870991890010c64427491ce00304608a0ce24134810918308744e20004f0c23063884410185101cd2002415c60c25cd20704900c0913c44890400d13cc1821c324005444f2071032410227d44912010ce0081c60913c124301244f0cc08920110c10240f3492010081827473890010c864608a1c12400cc2c60941c90c10060c21ce3482400460c23cd2070490124481821c124301130309238610f04038d28b20278904310e28478b0c26490407060cc10238824004e2ca19e6112430447de4503c60c024814b2861184490db0016d85103c70402440cc2c22876540c900124610308744e20004d2861020ce21900149120608e1c40400d13cc18274e1c304044c18309210f2400512861034c724808161030b1822090c111b65840f20100424365840d04090810325b69334700f20304a38a11e6420c92000585103cd1c100910350c2c71840890400db50f2881c40012431840c21ce3482410124481821c424300148818245d3870c00524481826472810035954892003510c111130309224810f04089f51244334920101a4d24470cd24800130b18261024d0481103071840cf24804244a1834c73c904808d0185102072410c438a11e64324d20101a4cd2470080c12996ce34a19e60300224538b28609e60124810d3ce30a09e40304920430b1822876540c90012861020ce348649001 10 17 4 6
def J_y := Q_y C_y.toArray
def X_y := dagCheckNodeFastBin M_7 G_y P_y J_y 2335 0 S_y V_y L_y
theorem R_y : RootOK 128 M_7 G_y J_y 2335 S_y V_y L_y E_y N_7 13 := ofRR Q_y
theorem T_y_0 : Rk 0 96 X_y := ofRk Q_y 0 96
theorem T_y_1 : Rk 96 96 X_y := ofRk Q_y 96 96
theorem T_y_2 : Rk 192 96 X_y := ofRk Q_y 192 96
theorem T_y_3 : Rk 288 96 X_y := ofRk Q_y 288 96
theorem T_y_4 : Rk 384 96 X_y := ofRk Q_y 384 96
theorem T_y_5 : Rk 480 96 X_y := ofRk Q_y 480 96
theorem T_y_6 : Rk 576 96 X_y := ofRk Q_y 576 96
theorem T_y_7 : Rk 672 96 X_y := ofRk Q_y 672 96
theorem T_y_8 : Rk 768 96 X_y := ofRk Q_y 768 96
theorem T_y_9 : Rk 864 96 X_y := ofRk Q_y 864 96
theorem T_y_a : Rk 960 96 X_y := ofRk Q_y 960 96
theorem T_y_b : Rk 1056 96 X_y := ofRk Q_y 1056 96
theorem T_y_c : Rk 1152 96 X_y := ofRk Q_y 1152 96
theorem T_y_d : Rk 1248 96 X_y := ofRk Q_y 1248 96
theorem T_y_e : Rk 1344 96 X_y := ofRk Q_y 1344 96
theorem T_y_f : Rk 1440 96 X_y := ofRk Q_y 1440 96
theorem T_y_g : Rk 1536 96 X_y := ofRk Q_y 1536 96
theorem T_y_h : Rk 1632 96 X_y := ofRk Q_y 1632 96
theorem T_y_i : Rk 1728 96 X_y := ofRk Q_y 1728 96
theorem T_y_j : Rk 1824 96 X_y := ofRk Q_y 1824 96
theorem T_y_k : Rk 1920 96 X_y := ofRk Q_y 1920 96
theorem T_y_l : Rk 2016 96 X_y := ofRk Q_y 2016 96
theorem T_y_m : Rk 2112 96 X_y := ofRk Q_y 2112 96
theorem T_y_n : Rk 2208 96 X_y := ofRk Q_y 2208 96
theorem T_y_o : Rk 2304 31 X_y := ofRk Q_y 2304 31
set_option maxHeartbeats 0 in
theorem Y_y : Rk 0 2335 X_y := (tM 0 1248 1087 X_y (tM 0 672 576 X_y (tM 0 384 288 X_y (tM 0 192 192 X_y (tM 0 96 96 X_y T_y_0 T_y_1) (tM 192 96 96 X_y T_y_2 T_y_3)) (tM 384 192 96 X_y (tM 384 96 96 X_y T_y_4 T_y_5) T_y_6)) (tM 672 288 288 X_y (tM 672 192 96 X_y (tM 672 96 96 X_y T_y_7 T_y_8) T_y_9) (tM 960 192 96 X_y (tM 960 96 96 X_y T_y_a T_y_b) T_y_c))) (tM 1248 576 511 X_y (tM 1248 288 288 X_y (tM 1248 192 96 X_y (tM 1248 96 96 X_y T_y_d T_y_e) T_y_f) (tM 1536 192 96 X_y (tM 1536 96 96 X_y T_y_g T_y_h) T_y_i)) (tM 1824 288 223 X_y (tM 1824 192 96 X_y (tM 1824 96 96 X_y T_y_j T_y_k) T_y_l) (tM 2112 192 31 X_y (tM 2112 96 96 X_y T_y_m T_y_n) T_y_o))))
set_option maxRecDepth 100000 in
theorem K_y : KnownBin C_y := (eK H_z (eK H_10 (eK H_l (eK H_f (eK H_11 (eK H_12 (eK H_13 (eK H_g (eK H_14 (eK H_15 (eK H_16 (eK H_17 (eK H_m (eK H_k (eK H_18 (eK H_19 (eK H_q (eK H_n (eK H_1a (eK H_p (eK H_c (eK H_1b (eK H_1c (eK H_1d (eK H_1e (eK H_1f (eK H_1g (eK H_1h (eK H_1i (eK H_1j (eK H_1k (eK H_t (eK H_1l (eK H_1m (eK H_1n (eK H_1o (eK H_1p (eK H_1q (eK H_1r (eK H_1s (eK H_1t (eK H_1u nilK))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_y : Bnd F_y := mkDagLower P_y J_y 0 A_y K_y Y_y R_y nbMem
def G_1v : Word := 0xfffffffffffffffffffffffffffffffefffffffffffffffefffefffefffeeca0
def F_1w := sF ((r6 0xffff0000ffff)) G_1v [0,1,2,3,5,6,7] 14
theorem H_1w : Bnd F_1w := dSB [s23,s45,s56,s67] H_y
def F_1v : Bound := (M_8,W_8,15,G_1v)
def E_1v := unpackWitnesses W_8 [2564,267272,526849,791554,1057281,1327617,1606145,1901057]
def C_1v : List Bound := [F_1w]
def P_1v := unpP 8 60 0x8088808480828081098909490929091940484044404240410888084808280818303830343032303106860646062606162028202420222021048404440424041410181014101210110383034303230313060e090d0c0e0c0d0282024202220212030b0307090b06070181014101210111020a0105080a0405
def D_1v : Nat := 0x0
def L_1v := extLB 1 2 D_1v 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_1v := stOf M_8 N_8 256 14 0 1 2 D_1v
def V_1v := dagMoves ([] : List (DagMoveRecord 256))
theorem A_1v : MvOK M_8 G_1v V_1v := dM (by decide +kernel)
def Q_1v (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_1v := Q_1v C_1v.toArray
def X_1v := dagCheckNodeFastBin M_8 G_1v P_1v J_1v 0 0 S_1v V_1v L_1v
theorem R_1v : RootOK 256 M_8 G_1v J_1v 0 S_1v V_1v L_1v E_1v N_8 14 := ofRR Q_1v
theorem Y_1v : Rk 0 0 X_1v := rfl
theorem K_1v : KnownBin C_1v := (eK H_1w nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1v : Bnd F_1v := mkDagLower P_1v J_1v 0 A_1v K_1v Y_1v R_1v nbMem
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 15 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) H_1v

end PEqualNP.Outside.L_meta_116645.Cert

namespace PEqualNP.Outside.L_meta_116645
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_116645.Contraction

def upperGates : List Gate := [⟨.or, [5, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [21, 20]⟩]
def graphList : List Nat := [0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]
def edgeValue (s : List Bool) : Bool := decide (∃ i < graphList.length / 2,
  s.getD (graphList.getD (2*i) 0) false = true ∧ s.getD (graphList.getD (2*i+1) 0) false = true)
theorem upper_shape : ∀ g ∈ upperGates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩
def edgeAt (s : List Bool) (i : Nat) : Bool :=
  s.getD (graphList.getD (2 * i) 0) false && s.getD (graphList.getD (2 * i + 1) 0) false
def edgeBool (s : List Bool) : Bool :=
  (List.range (graphList.length / 2)).any (edgeAt s)
theorem edgeValue_eq (s : List Bool) : edgeValue s = edgeBool s := by
  unfold edgeValue edgeBool edgeAt
  cases h : (List.range (graphList.length / 2)).any
    (fun i => s.getD (graphList.getD (2 * i) 0) false && s.getD (graphList.getD (2 * i + 1) 0) false)
  · simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, not_and] at h
    exact decide_eq_false (fun ⟨i, hi, h1, h2⟩ => h i hi h1 h2)
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    exact decide_eq_true h
def bits8 (n : Nat) : List Bool :=
  [n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5, n.testBit 6, n.testBit 7]
theorem ofFn_bits8 (n : Nat) : List.ofFn (fun k : Fin 8 => n.testBit k.val) = bits8 n := by
  simp [List.ofFn_succ, List.ofFn_zero, bits8]
def checkUpper : Nat → List Bool → Bool
  | 0, s => Circuit.eval ⟨upperGates, 22⟩ s == edgeBool s
  | k + 1, s => checkUpper k (false :: s) && checkUpper k (true :: s)
set_option maxHeartbeats 0 in
theorem checkUpper_ok : checkUpper 8 [] = true := by decide +kernel
theorem checkUpper_at : ∀ (k : Nat) (s : List Bool), checkUpper k s = true →
    ∀ (t : List Bool), t.length = k → Circuit.eval ⟨upperGates, 22⟩ (t.reverse ++ s) = edgeBool (t.reverse ++ s)
  | 0, s, h, [], _ => beq_iff_eq.mp h
  | k + 1, s, h, b :: t, hl => by
    simp only [checkUpper, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.reverse_cons, List.append_assoc]
    cases b
    · exact checkUpper_at k (false :: s) h.1 t hl
    · exact checkUpper_at k (true :: s) h.2 t hl
theorem upper_sem (x : Fin 8 → Bool) :
    Circuit.eval ⟨upperGates, 22⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  rw [edgeValue_eq]
  have hlen : (List.ofFn x).reverse.length = 8 := by simp
  simpa using checkUpper_at 8 [] checkUpper_ok (List.ofFn x).reverse hlen
def truthInputs : List (BitVec 256) := Cert.qBase.map (BitVec.ofNat 256)
def truthGoal : BitVec 256 := BitVec.ofNat 256 Cert.qGoal
set_option maxHeartbeats 0 in
theorem hbankB : treeBlock 0 256 (fun i => truthInputs.map (fun v => v.getLsbD i) == bits8 i) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem hgraphB : treeBlock 0 256 (fun i => truthGoal.getLsbD i == edgeBool (bits8 i)) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem countBinary (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 15)
    (gates : List Gate) (o : Nat) (hfan : FanInTwo ⟨gates, o⟩)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    15 ≤ countNonNot gates := by
  let eb := gates.foldl hcsStep truthInputs
  have same : eb.getD o 0 = truthGoal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let x : Fin 8 → Bool := fun k => j.testBit k.val
    have hbank : truthInputs.map (fun v => v.getLsbD j) = List.ofFn x := by
      dsimp only [x]; rw [ofFn_bits8]
      have hb0 := treeBlock_at hbankB (Nat.zero_le j) (by omega)
      exact beq_iff_eq.mp hb0
    have hgraph : truthGoal.getLsbD j = edgeValue (List.ofFn x) := by
      dsimp only [x]; rw [ofFn_bits8, edgeValue_eq]
      have hg0 := treeBlock_at hgraphB (Nat.zero_le j) (by omega)
      exact beq_iff_eq.mp hg0
    have bits := hcsFoldBits truthInputs ⟨j,hj⟩ gates hfan
    calc
      (eb.getD o 0).getLsbD j = (eb.map fun v => v.getLsbD j).getD o false := hcsGetDBit eb j o
      _ = edgeValue (List.ofFn x) := by
        dsimp only [eb]
        rw [bits, hbank]
        exact he x
      _ = truthGoal.getLsbD j := hgraph.symm
  have hroot : truthInputs.map BitVec.toNat = Cert.qBase := by decide +kernel
  have hr : ∀ v ∈ truthInputs, AvBin (fullMask 256) Cert.qBase v.toNat := by
    intro v hv
    apply Or.inr (Or.inr (Or.inl ?_))
    rw [← hroot]
    exact List.mem_map_of_mem hv
  obtain ⟨vs, len, built, reach⟩ := hcsBuildsBin truthInputs Cert.qBase gates hr hfan
  have av : AvBin (fullMask 256) (vs ++ Cert.qBase) Cert.qGoal := by
    rw [show Cert.qGoal = truthGoal.toNat by decide +kernel, ← same, List.getD_eq_getElem?_getD]
    cases h : eb[o]? with
    | none => exact Or.inl rfl
    | some v => exact reach v (List.mem_of_getElem? h)
  exact (lb vs built av).trans len

theorem finish (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 15)
    (gates : List Gate) (o : Nat)
    (hg : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    ∃ (out : List Gate) (p : Nat),
      (∀ g ∈ out, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ out.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, Circuit.eval ⟨out,p⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
  by_cases hn : ∃ g ∈ gates, g.op = .not
  · have hfan : FanInTwo ⟨gates,o⟩ := by
      intro g h
      obtain ⟨hop, len⟩ := hg g h
      refine ⟨?_, len⟩
      rcases hop with h | h | h <;> simp [h]
    have floor := countBinary lb gates o hfan he
    have used := countNonNot_le_sub hn
    refine ⟨upperGates,22,upper_shape,?_,upper_sem⟩
    change 15 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,Nat.le_refl _,he⟩
    intro g h
    obtain ⟨hop, len⟩ := hg g h
    refine ⟨?_,len⟩
    rcases hop with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (hn ⟨g,h,h₃⟩).elim

end PEqualNP.Outside.L_meta_116645

theorem PEqualNP.Outside.L_meta_116645 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_116645.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_116645.Cert.rootLower
