import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_121184.Contraction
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
end PEqualNP.Outside.L_meta_121184.Contraction
namespace PEqualNP.Outside.L_meta_121184.Cert
open PEqualNP.Outside.L_meta_121184.Contraction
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
def qGoal : Word := 0xfffffffffffffffffffffffefffffffefffffffefffffffaffffeeeeeeee0000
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
def U_0 : DagMoveRecord 256 := ([s12],pX 0xfac650,pX 0xfac650)
def U_1 : DagMoveRecord 256 := ([s12,s34],pX 0xfab850,pX 0xfab850)
def U_2 : DagMoveRecord 256 := ([s23],pX 0xfac4c8,pX 0xfac4c8)
def U_3 : DagMoveRecord 256 := ([s01,s12],pX 0xfac611,pX 0xfac642)
def U_4 : DagMoveRecord 256 := ([s01,s13,s23],pX 0xfac419,pX 0xfac2c2)
def U_5 : DagMoveRecord 256 := ([s01,s23],pX 0xfac4c1,pX 0xfac4c1)
def U_6 : DagMoveRecord 256 := ([s01],pX 0xfac681,pX 0xfac681)
def U_7 : DagMoveRecord 256 := ([s02,s13],pX 0xfac21a,pX 0xfac21a)
def U_8 : DagMoveRecord 256 := ([s13,s23],pX 0xfac458,pX 0xfac2d0)
def U_9 : DagMoveRecord 256 := ([s34],pX 0xfab888,pX 0xfab888)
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
def G_1 : Word := 0xfee0
def F_2 := sF 0x5555 G_1 [1,2,3] 4
theorem H_2 : Bnd F_2 := dSB [s01,s12,s23] H_0
def F_1 : Bound := (M_4,W_4,5,G_1)
def E_1 := unpackWitnesses W_4 [2564,265220,526849,791041]
def C_1 : List Bound := [F_2]
def P_1 := unpP 4 54 0x8f4f2f3e0d1c0b1a1f490e293d072c164a8586258d4d8e8b4e2b1b3a0a093f39472e17271d06360c35054c8c3b372a268a8919154645
def D_1 : Nat := 0x0
def L_1 := extLB 1 2 D_1 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_1 := stOf M_4 N_4 16 4 0 1 2 D_1
def V_1 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_1 : MvOK M_4 G_1 V_1 := dM (by decide +kernel)
def Q_1 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_1 := Q_1 C_1.toArray
def X_1 := dagCheckNodeFastBin M_4 G_1 P_1 J_1 0 0 S_1 V_1 L_1
theorem R_1 : RootOK 16 M_4 G_1 J_1 0 S_1 V_1 L_1 E_1 N_4 4 := ofRR Q_1
theorem Y_1 : Rk 0 0 X_1 := rfl
theorem K_1 : KnownBin C_1 := (eK H_2 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1 : Bnd F_1 := mkDagLower P_1 J_1 0 A_1 K_1 Y_1 R_1 nbMem
def G_3 : Word := 0xffe8
def F_3 : Bound := (M_4,W_4,5,G_3)
def E_3 := unpackWitnesses W_4 [1538,263681,526849,790528]
def C_3 : List Bound := [F_0]
def P_3 := unpP 4 44 0x4f2f0d1c0b1a49291f070e162c254a434d2b4e091b182e0a471d28270c17054806034c2a1926464508151323
def D_3 : Nat := 0x0
def L_3 := extLB 1 2 D_3 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_3 := stOf M_4 N_4 16 4 0 1 2 D_3
def V_3 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_3 : MvOK M_4 G_3 V_3 := dM (by decide +kernel)
def Q_3 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_3 := Q_3 C_3.toArray
def X_3 := dagCheckNodeFastBin M_4 G_3 P_3 J_3 0 0 S_3 V_3 L_3
theorem R_3 : RootOK 16 M_4 G_3 J_3 0 S_3 V_3 L_3 E_3 N_4 4 := ofRR Q_3
theorem Y_3 : Rk 0 0 X_3 := rfl
theorem K_3 : KnownBin C_3 := (eK H_0 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_3 : Bnd F_3 := mkDagLower P_3 J_3 0 A_3 K_3 Y_3 R_3 nbMem
def G_4 : Word := 0xfee8
def F_5 := sF 0xf0f G_4 [0,1,3] 4
theorem H_5 : Bnd F_5 := dSB [s23] H_0
def F_6 := sF 0x3333 G_4 [0,2,3] 4
theorem H_6 : Bnd F_6 := dSB [s12,s23] H_0
def F_4 : Bound := (M_4,W_4,7,G_4)
def E_4 := unpackWitnesses W_4 [1538,263681,526849,791041]
def C_4 : List Bound := [F_5,F_0,F_6,F_2]
def P_4 := unpP 4 50 0x8f4f2f0d1c0b1a4929071f160e852c254a8386438d4d8b8e2b4e091b472e0a271d17050c06034c8c8a892a26464519151323
def D_4 : Nat := 0x46144c69920f90648132078
def L_4 := extLB 3 13 D_4 0x320aaca1 0x2d140 0x16484323248a1231391085063372999948d88664423 5 2 6 3 10 3 4
def S_4 := stOf M_4 N_4 16 6 7 3 13 D_4
def V_4 := dagMoves ([U_2,U_0,U_8,U_6,U_5,U_3,U_4,U_7] : List (DagMoveRecord 256))
theorem A_4 : MvOK M_4 G_4 V_4 := dM (by decide +kernel)
def Q_4 (c : Array Bound) : Nat → List Bound := palB c 0x57 0x40 0xe4 1 4 3 2
def J_4 := Q_4 C_4.toArray
def X_4 := dagCheckNodeFastBin M_4 G_4 P_4 J_4 7 0 S_4 V_4 L_4
theorem R_4 : RootOK 16 M_4 G_4 J_4 7 S_4 V_4 L_4 E_4 N_4 6 := ofRR Q_4
theorem Y_4 : Rk 0 7 X_4 := ofRk Q_4 0 7
theorem K_4 : KnownBin C_4 := (eK H_5 (eK H_0 (eK H_6 (eK H_2 nilK))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_4 : Bnd F_4 := mkDagLower P_4 J_4 0 A_4 K_4 Y_4 R_4 nbMem
def G_7 : Word := 0xfffefec0
def F_8 := sF 0x55555555 G_7 [1,2,3,4] 7
theorem H_8 : Bnd F_8 := dSB [s01,s12,s23,s34] H_4
def F_7 : Bound := (M_5,W_5,8,G_7)
def E_7 := unpackWitnesses W_5 [4616,265220,527362,791041,1057281]
def C_7 : List Bound := [F_8]
def P_7 := unpP 5 60 0xcd0d1dc12234561c4ac0d4af42c144384b2f4b12386a2706f0ac091ec4e028871682d1a4470e40c09ca6060a901866462182d4ad2508c852121cc6b4310a1484a19ca7844310a44621909
def D_7 : Nat := 0x0
def L_7 := extLB 1 2 D_7 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_7 := stOf M_5 N_5 32 7 0 1 2 D_7
def V_7 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_7 : MvOK M_5 G_7 V_7 := dM (by decide +kernel)
def Q_7 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_7 := Q_7 C_7.toArray
def X_7 := dagCheckNodeFastBin M_5 G_7 P_7 J_7 0 0 S_7 V_7 L_7
theorem R_7 : RootOK 32 M_5 G_7 J_7 0 S_7 V_7 L_7 E_7 N_5 7 := ofRR Q_7
theorem Y_7 : Rk 0 0 X_7 := rfl
theorem K_7 : KnownBin C_7 := (eK H_8 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_7 : Bnd F_7 := mkDagLower P_7 J_7 0 A_7 K_7 Y_7 R_7 nbMem
def G_9 : Word := 0xfffafcc0
def F_a := sF 0x99999999 G_9 [0,2,3,4] 7
theorem H_a : Bnd F_a := dSB [f1,s12,s23,s34] H_4
def F_9 : Bound := (M_5,W_5,7,G_9)
def E_9 := unpackWitnesses W_5 [8720,265220,527362,791554,1057281]
def C_9 : List Bound := [F_a]
def P_9 := unpP 5 60 0x4b0561c4ac2f4354bd0b270142bc4b1ecb14392a1686f2386a0e44e0ac870602d028474c40c09ca692a46018664e65a95918862142d4ad4b52b2508c4310a1cc6b19ca794c311284621a11
def D_9 : Nat := 0x0
def L_9 := extLB 1 2 D_9 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_9 := stOf M_5 N_5 32 6 0 1 2 D_9
def V_9 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_9 : MvOK M_5 G_9 V_9 := dM (by decide +kernel)
def Q_9 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_9 := Q_9 C_9.toArray
def X_9 := dagCheckNodeFastBin M_5 G_9 P_9 J_9 0 0 S_9 V_9 L_9
theorem R_9 : RootOK 32 M_5 G_9 J_9 0 S_9 V_9 L_9 E_9 N_5 6 := ofRR Q_9
theorem Y_9 : Rk 0 0 X_9 := rfl
theorem K_9 : KnownBin C_9 := (eK H_a nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_9 : Bnd F_9 := mkDagLower P_9 J_9 0 A_9 K_9 Y_9 R_9 nbMem
def G_b : Word := 0xfffceac0
def F_c := sF 0x550055 G_b [1,2,4] 4
theorem H_c : Bnd F_c := dSB [s01,s12,s24,s34] H_0
def F_d := sF 0xaa00aa G_b [1,2,4] 4
theorem H_d : Bnd F_d := dSB [f0,s01,s12,s24,s34] H_0
def F_e := sF 0x21212121 G_b [0,3,4] 4
theorem H_e : Bnd F_e := dSB [f2,s13,s24] H_0
def F_f := sF 0x9090909 G_b [0,3,4] 4
theorem H_f : Bnd F_f := dSB [f1,s13,s24] H_0
def F_b : Bound := (M_5,W_5,7,G_b)
def E_b := unpackWitnesses W_5 [4616,265220,527362,791041,1057794]
def C_b : List Bound := [F_c,F_d,F_e,F_f]
def P_b := unpP 5 60 0x1dc1242c9c158af12c7b0d50e6245a0508e524391bc2b024181386921d940b42711d522a58629a29518061999c569188e6358ccb586214848942b54e6398d1cc6b19ca752c520a44621909
def D_b : Nat := 0x1328cd0bd08d07c
def L_b := extLB 2 12 D_b 0x44e1 0x8 0x37f73 5 2 2 2 6 2 1
def S_b := stOf M_5 N_5 32 6 5 2 12 D_b
def V_b := dagMoves ([U_0] : List (DagMoveRecord 256))
theorem A_b : MvOK M_5 G_b V_b := dM (by decide +kernel)
def Q_b (c : Array Bound) : Nat → List Bound := palB c 0xf 0x40 0x78 1 4 3 2
def J_b := Q_b C_b.toArray
def X_b := dagCheckNodeFastBin M_5 G_b P_b J_b 5 0 S_b V_b L_b
theorem R_b : RootOK 32 M_5 G_b J_b 5 S_b V_b L_b E_b N_5 6 := ofRR Q_b
theorem Y_b : Rk 0 5 X_b := ofRk Q_b 0 5
theorem K_b : KnownBin C_b := (eK H_c (eK H_d (eK H_e (eK H_f nilK))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_b : Bnd F_b := mkDagLower P_b J_b 0 A_b K_b Y_b R_b nbMem
def G_g : Word := 0xd4
def F_g : Bound := (M_3,W_3,4,G_g)
def E_g := unpackWitnesses W_3 [1027,263168,526336]
def C_g : List Bound := []
def P_g := unpP 3 16 0x1ce72ab9e3cc18a7efb0409a
def D_g : Nat := 0xe
def L_g := extLB 1 4 D_g 0x1 0x0 0x0 1 1 0 0 1 1 0
def S_g := stOf M_3 N_3 8 3 1 1 4 D_g
def V_g := dagMoves ([] : List (DagMoveRecord 256))
theorem A_g : MvOK M_3 G_g V_g := dM (by decide +kernel)
def Q_g (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_g := Q_g C_g.toArray
def X_g := dagCheckNodeFastBin M_3 G_g P_g J_g 1 0 S_g V_g L_g
theorem R_g : RootOK 8 M_3 G_g J_g 1 S_g V_g L_g E_g N_3 3 := ofRR Q_g
theorem Y_g : Rk 0 1 X_g := ofRk Q_g 0 1
theorem K_g : KnownBin C_g := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_g : Bnd F_g := mkDagLower P_g J_g 0 A_g K_g Y_g R_g nbMem
def G_h : Word := 0xe4
def F_h : Bound := (M_3,W_3,3,G_h)
def E_h := unpackWitnesses W_3 [1027,263168,526849]
def C_h : List Bound := []
def P_h := unpP 3 16 0x1ce3e719e74588a7e694d09a
def D_h : Nat := 0xe
def L_h := extLB 1 4 D_h 0x1 0x0 0x0 1 1 0 0 1 1 0
def S_h := stOf M_3 N_3 8 2 1 1 4 D_h
def V_h := dagMoves ([] : List (DagMoveRecord 256))
theorem A_h : MvOK M_3 G_h V_h := dM (by decide +kernel)
def Q_h (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_h := Q_h C_h.toArray
def X_h := dagCheckNodeFastBin M_3 G_h P_h J_h 1 0 S_h V_h L_h
theorem R_h : RootOK 8 M_3 G_h J_h 1 S_h V_h L_h E_h N_3 2 := ofRR Q_h
theorem Y_h : Rk 0 1 X_h := ofRk Q_h 0 1
theorem K_h : KnownBin C_h := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_h : Bnd F_h := mkDagLower P_h J_h 0 A_h K_h Y_h R_h nbMem
def G_i : Word := 0xfed4
def F_j := sF 0x3333 G_i [0,2,3] 3
theorem H_j : Bnd F_j := dSB [s12,s23] H_h
def F_k := sF 0xf0f G_i [0,1,3] 3
theorem H_k : Bnd F_k := dSB [s23] H_h
def F_i : Bound := (M_4,W_4,6,G_i)
def E_i := unpackWitnesses W_4 [1027,263168,526336,791041]
def C_i : List Bound := [F_g,F_j,F_k]
def P_i := unpP 4 50 0x8f5e3e0d1c0b1f1a0e073d165b3486528d5f5c8e8b1b3a3f0a091d39560c17365906148482125d8c8a893b37575419040232
def D_i : Nat := 0x9e79e50c49ca98a9d99999191d1078
def L_i := extLB 3 12 D_i 0x92020b900a8601 0x320002b102840 0x90e0c241448b47358c691dce33 7 3 5 2 10 4 1
def S_i := stOf M_4 N_4 16 5 10 3 12 D_i
def V_i := dagMoves ([U_0] : List (DagMoveRecord 256))
theorem A_i : MvOK M_4 G_i V_i := dM (by decide +kernel)
def Q_i (c : Array Bound) : Nat → List Bound := palB c 0x1f 0x18 0x24 1 3 2 2
def J_i := Q_i C_i.toArray
def X_i := dagCheckNodeFastBin M_4 G_i P_i J_i 10 0 S_i V_i L_i
theorem R_i : RootOK 16 M_4 G_i J_i 10 S_i V_i L_i E_i N_4 5 := ofRR Q_i
theorem Y_i : Rk 0 10 X_i := ofRk Q_i 0 10
theorem K_i : KnownBin C_i := (eK H_g (eK H_j (eK H_k nilK)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_i : Bnd F_i := mkDagLower P_i J_i 0 A_i K_i Y_i R_i nbMem
def G_l : Word := 0xfffefac0
def F_l : Bound := (M_5,W_5,7,G_l)
def E_l := unpackWitnesses W_5 [4616,265220,527362,791041,1057281]
def C_l : List Bound := [F_a]
def P_l := unpP 5 60 0x15812234351c4ac050af42cbd2c50e12c9c1bc8e5247b1394c0245a0b42b21c390306911c182a42729952518061995a460b586214250ad538732310c84a111486b19ca752c310a44621909
def D_l : Nat := 0x0
def L_l := extLB 1 2 D_l 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_l := stOf M_5 N_5 32 6 0 1 2 D_l
def V_l := dagMoves ([] : List (DagMoveRecord 256))
theorem A_l : MvOK M_5 G_l V_l := dM (by decide +kernel)
def Q_l (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_l := Q_l C_l.toArray
def X_l := dagCheckNodeFastBin M_5 G_l P_l J_l 0 0 S_l V_l L_l
theorem R_l : RootOK 32 M_5 G_l J_l 0 S_l V_l L_l E_l N_5 6 := ofRR Q_l
theorem Y_l : Rk 0 0 X_l := rfl
theorem K_l : KnownBin C_l := (eK H_a nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_l : Bnd F_l := mkDagLower P_l J_l 0 A_l K_l Y_l R_l nbMem
def G_m : Word := 0xfee4
def F_m : Bound := (M_4,W_4,6,G_m)
def E_m := unpackWitnesses W_4 [1027,263168,526849,791041]
def C_m : List Bound := [F_6,F_k,F_h]
def P_m := unpP 4 50 0x8f4f3e0d1c0b1f1a0e493d074a1686858e4e8d1b4d0a8b393a170906473f35361d82050c42124c8c8a893b37464519150232
def D_m : Nat := 0x230da040f2680c2c71910ec8664132078
def L_m := extLB 3 13 D_m 0x12403a5400601 0xc40500000080 0x122cc4e6d3140e4c319cee533 7 3 6 3 9 4 1
def S_m := stOf M_4 N_4 16 5 10 3 13 D_m
def V_m := dagMoves ([U_2] : List (DagMoveRecord 256))
theorem A_m : MvOK M_4 G_m V_m := dM (by decide +kernel)
def Q_m (c : Array Bound) : Nat → List Bound := palB c 0x1f 0x18 0x24 1 3 2 2
def J_m := Q_m C_m.toArray
def X_m := dagCheckNodeFastBin M_4 G_m P_m J_m 10 0 S_m V_m L_m
theorem R_m : RootOK 16 M_4 G_m J_m 10 S_m V_m L_m E_m N_4 5 := ofRR Q_m
theorem Y_m : Rk 0 10 X_m := ofRk Q_m 0 10
theorem K_m : KnownBin C_m := (eK H_6 (eK H_k (eK H_h nilK)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_m : Bnd F_m := mkDagLower P_m J_m 0 A_m K_m Y_m R_m nbMem
def G_n : Word := 0xf6
def F_n : Bound := (M_3,W_3,4,G_n)
def E_n := unpackWitnesses W_3 [512,262659,526336]
def C_n : List Bound := []
def P_n := unpP 3 12 0x1dc19e7457c2684641
def D_n : Nat := 0x120e510a510a1942281c
def L_n := extLB 2 11 D_n 0xc69301 0xd00 0xb20d28 6 3 2 1 9 3 0
def S_n := stOf M_3 N_3 8 3 7 2 11 D_n
def V_n := dagMoves ([] : List (DagMoveRecord 256))
theorem A_n : MvOK M_3 G_n V_n := dM (by decide +kernel)
def Q_n (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_n := Q_n C_n.toArray
def X_n := dagCheckNodeFastBin M_3 G_n P_n J_n 7 0 S_n V_n L_n
theorem R_n : RootOK 8 M_3 G_n J_n 7 S_n V_n L_n E_n N_3 3 := ofRR Q_n
theorem Y_n : Rk 0 7 X_n := ofRk Q_n 0 7
theorem K_n : KnownBin C_n := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_n : Bnd F_n := mkDagLower P_n J_n 0 A_n K_n Y_n R_n nbMem
def G_o : Word := 0xfffefed4
def F_p := sF 0x3030303 G_o [0,3,4] 4
theorem H_p : Bnd F_p := dSB [s13,s24] H_0
def F_q := sF 0xf0f0f0f G_o [0,1,3,4] 6
theorem H_q : Bnd F_q := dSB [s23,s34] H_m
def F_r := sF 0x33333333 G_o [0,2,3,4] 6
theorem H_r : Bnd F_r := dSB [s12,s23,s34] H_m
def F_s := sF 0xff00ff G_o [0,1,2,4] 6
theorem H_s : Bnd F_s := dSB [s34] H_i
def F_t := sF 0x5500aa G_o [0,1,2] 4
theorem H_t : Bnd F_t := dSB [f4] H_g
def F_u := sF 0x55aa G_o [0,1,2] 4
theorem H_u : Bnd F_u := dSB [f3] H_g
def F_v := sF 0x3033030 G_o [0,2,3] 4
theorem H_v : Bnd F_v := dSB [f4,s12,s23] H_n
def F_w := sF 0xf00f0 G_o [0,1,2] 4
theorem H_w : Bnd F_w := dSB [f4,s12] H_n
def F_x := sF 0xff0 G_o [0,1,2] 4
theorem H_x : Bnd F_x := dSB [f3,s12] H_n
def F_y := sF 0x3030c0c G_o [0,1,3] 4
theorem H_y : Bnd F_y := dSB [f4,s23] H_n
def F_z := sF 0x3300330 G_o [0,2,4] 4
theorem H_z : Bnd F_z := dSB [f3,s12,s24,s34] H_n
def F_10 := sF 0x3300cc G_o [0,1,2] 4
theorem H_10 : Bnd F_10 := dSB [f4] H_n
def F_11 := sF 0x33cc G_o [0,1,2] 4
theorem H_11 : Bnd F_11 := dSB [f3] H_n
def F_12 := sF 0x30c030c G_o [0,1,4] 4
theorem H_12 : Bnd F_12 := dSB [f3,s24,s34] H_n
def F_o : Bound := (M_5,W_5,9,G_o)
def E_o := unpackWitnesses W_5 [1027,263168,526336,791041,1057281]
def C_o : List Bound := [F_g,F_p,F_i,F_q,F_r,F_s,F_t,F_e,F_k,F_f,F_u,F_v,F_w,F_x,F_y,F_z,F_10,F_11,F_12]
def P_o := unpP 5 60 0x8703384d1c048721dc71044352bd0d0510e2b0b10ad0b1bc0a1a82d1a4092f40c09ca61eca9018660e6048082406104408224621885212844b52b50c429091cc6b19ca7290310a40400862
def D_o : Nat := 0x4791f49915498f68b0e6284df698de6b8dc698d66a0cc6b8cb698c5698be8b0b76b8b26b8b06a0ae498ad49cac49aac498ac48aac49caa47aaa6b0a94b0a94a0a96a0a86b8a76b8a46a0a2492a1482a12909d6a0946909269c8f4728f8b08e6a08e4988d6b08b4a08a6a0888a08768486680854607b8a0776a071680706b86b4706b2a0676a0646806324061240606b85f6a05d4605d6b85b4925848258066504784f6b84e6a84e8b24d09c4d0924b072458b2438a24309c43058428b4418b0410724147840052400523f6b83e6bc3d6ba3d6b83d6aa3d4723d2743d6bc3b69a3b4723b2643b8d03a6d03a6c03a8d0378b2368a236484362b236252368c0350b835058356b2336a2336b8316bc306ba306b8306aa30472306bc2e69a2e4722e2742e8d02d6d02d6c02d49c2b8c0288b2278a2276a42768427484272b2272a227252276b2266a2266b2256a22507c254962449224486244822446624246246b2236a22307c236b2226a22207c220482269021290208b21f8a21f69c1f4721f2741f8b41e6a41e8c01d4981d8c01c2501c8a01b8b2198a2196a4196a019684194b2194a2194621929c1927a1925c196a41868018462186921729217242170b417098166a21548415464152a21506415058148a413242130b4132b4120bc120ac126a411684114b411084116b81027010070100700f6b20d6a20d4a40d4a00d27c0d6a40c6840c4a40c4840c4600c2bc0c29c0c6b20b6a20b2640b07c0b6b20a6a20a07c0a0380a6a4090bc090ac098b6088b20849c0849a084980848a0805608052088b6078b2078a6078a20749e0749c074860747a070560705207046076b4064b4064a4066b6056b2056a6056a205686054b6054b20507e0507c050660505e0505c05046056b6046b2046a6046a204686044b6044b2044a6044a20407e0407c0405c0405a040580404a0403a048b6038a6036a403684034b6034a60348603462032b403284030bc030b4030ac030a40309c030840305c036b6026a602686022a402264020b4020a402064024960148601466010960108601046010260103e00
def L_o := extLB 9 20 D_o 0x990400000000000000000000000000000009884000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002601000000000000000000000000000000000000000000000000000025e100000000000000000000097065a100025810000000000000000025610000000000000000000000000000000254194840000000000000000094040000000000000000000024e10000000000000000000009304000000000000024a10002481000246191063c400023828c8e3018b8400000022c100022a1898800000000008904000000000000000000000000000222100022010000000870a18285840008506121000210183860c182840000000000000000000000000000000820400000000008184000000000000000008106021000000000000007f8800000000007f040000001fa17e040007d85f417c840007b880007b040000001e820000000000000000000000001e617905e0277080007684000000000000000007604000748dd01728dc627105c216d980006b91a83000000069859c5658c0006488000640586500017e45e0c0005d8400000017415921602568d4e6520d4044f853c14c952e24a89262490400043ad0834010fe13d14f213b0ce633790d8335840003314be72d90ae42a0c98820ac7c318b44300844108009c001 0x2270c4c100000000000000000000000000000089420000000000088c4000000044228802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008784000000043a186490c0400042e1000000021608000854200000000000844800020d20000000106060b0c14181c7000400040c181430206030c04180430005fe100000000fe840003f810000fd8400000000000fd05f813ee17d82f79ded13d817ac2f50400000007a04f309e50800078c4f1040003c21000000000003c0100000001df0800077820001dd0bb437642eb89d6080007504e9080003a2173c40001cd1398172c20001ca0b92172020001c70b8a270c4e105c0100006fc2df05bc100006e080001b7080006d82000000000006d42d89000000000000d804000000000000001af0800000000001ae0b5a10000000000000006b02d584000000069c8d30400000000000d28400034240000cf899e080000000cc9400000000000cb8800000006544c988000322200000000000320162cac2997f32eaa5b8eb609644000057ca00015740000544c00014c2a942514aa1893c3a6c64b52950d214a3c345528814000210841c2820c000000040080000fd19e4b3b8871acde28000364a6c04d329a0333846510c7198452f4a5d0cb7196452a1451189e21382264648248c210c6214200000000000210200000000fe51e0e3a106f28dc11a0c321000009f50ee817b01d9020d0384039c0038000 0x2640b39802c6609319824ce608f19802c262070988246600b09801c25c56196949650504968492501049615825ed4095158a245439794965e4e69784925e0e59594964e5049584924e1048b150a20540961382520b87c82222c0749534c21e4c09514821c5008a84ca1a54295b5ca1854086140a1214185a402540b08404022c5609102c2420b09002c2004889282e2480b48f82c22e0947b02222c07693b5c23c0b07f93023a0b08e02ca4c1708d82ca4ed708d02c2320b09182c22a0709335022a1607f0206229009184c238d408db422349088e23d238d608ca422304c68dc585ea0b08a01c5e80b08981c2280908a84c2260928a349a26d0488158224d408395021e5608715821a5608615820c5007c1202040f0859581fa4c0889281f84c086b50218d008185c218d088494e2104b87c122214d007b93020cd0282146a024b8820462020b87d8202080c0818581f408081258202101802502005407c8581ec1417fa505fa9037f24e5fc8fa7f14e1fc4f87ea501f01607e2405f69397d23e1f65387d13e1ee1297c2401f05017a82c1ea0717a02c1e80727ab499e8d0473b501ccd43779495de4a6778491de0a57015958e5474f9411c01646385193e1056f95958c545789291be164630511e20a57094b5bc5256414358a505799331c212c6f04919010c628410dc04e7224c5ba565621515e04a46e859188144780291d8d306d9689db144763521cad096e2595869446595a0da488360225da5254e9315d64a44e8311d60a74e151dd45254e1315d44a64e0519d41244e0311d40a56d1595845454d9211b4164610511360856c959582545761391b21646085117e5804c9405b0965602515348c64f1420d60886b96816e1316b15957c5474c1415ca4e46b05917c1464c0419c89316a95957a545719291aa1645e8515a85655e151d2e5054b9315c44a46a0591781464b84112e0c46cc60146580659381ad1486ab521b2d36489529a41786984d1940b82f0221460746cc68144580479401a8d494b241920548471409a2178668411920b82e8221440766b56891a540469400ea4c06803cd18d4946342d9e97967a4e9185484614299e1786784e1105015d95152a4c64484299516664c5190e10843832183180519681580b05f45217ad4860b4d0d448a5c85e1620b85782d1560b0530250b40885181d1831a05116816e1305502c178d494a2410d248a5c05e1741345802e15c0b45482c14a0942c8221440765f56896c1705b04c16a0f05402cd16d4945b4297697a5a05e16813834130d6697959a4e0ce4c25985e1661385682c1480905081c1421683301296316658451d2690949a3295f1665745195a13a5634b956d2655343952d065393394d16652c519481392b82c14007251c599451465084e13ad804c3501225a04e36012ed004816890c5403c05c12ed084b2591289444795a11c560431420ca4883e8560e40b82b0221249044695a10a500321220f81583882e514d00461680b84803803c1165a031930508d02421500c44c14535a508d0940a5e4ee9384515a108508309301021783b84e0b84884005e0ec1383a84290d14a422418f455a3792e0f41583782e0c00482f8124d498136a380d45802f0680b418134a604ca900349600ca5002e8680b21802b040cc8941322408c8540321408d516634c51cc690931a328cc5382e05a8bd1662ec51cb89092e2328b850a2d84e8b51662cc518b01392b82c89714e25451088d482034207e9082223d47a56d1e15946054d17951c4050d2692b4984a50a92107a16c1e05906014c1785184010c0a82101e04c2235a07c9091d95b4745651715345a5470f94343c4c52192b4844a5209234264841d85b0741641705305a1460f84303c0c40982101c04e2045a47256d16153c3a5050e9314224841c85b05814e0e84103a0c40882101a04e1ec5b8791661dc5387514515a534549470e2434388cc109528305080c13286c13e1a84e86810e0a84202a0c8050220420761845b85f1661745385b1470da434368cc1095a01848a1384f84c13a098420260c8048220164880402281f16e0745341894b05a424168ca0594281010a03b4b80cd0d0214b40650f0113340448e01033 14 5 15 5 11 9 2
def S_o := stOf M_5 N_5 32 8 307 9 20 D_o
def V_o := dagMoves ([U_9,U_0,U_1] : List (DagMoveRecord 256))
theorem A_o : MvOK M_5 G_o V_o := dM (by decide +kernel)
def Q_o (c : Array Bound) : Nat → List Bound := palB c 0xd00000000000000000d34000cc0000000000000000000033000cf3033000000000033cc0cc0cc0000033cc0000b00000000ae7cc0000cf3cddceb033cf2af2cb2032cb2000ac0cb2cb1000c40031c7100002b00002bc7102a000031031c71c71671000c40000031c71ab1031c67c30c00c28030c25befaaabef0295a9bc0beeb80baebaebad000b6d000b6d02db40b40b6996db1d95a7ecb19b2c000b0002c02c9e308b2cb99e4d36c59929a67918a89882dd7076ce11b41c94f92068a66238e92461804a28a9e38578499167d58d73603285288140df7c65152ca2ca28928a 0x14129db4d5a5ed29691b475a2ed11685b4159fecf9679b3b59cece166db35599ecc9661b2f596ecb1655b29593ec99649b23590ec8163db1d58dec69631b1758aec51625b11587ec38718b8a9c4501a80940264012000 0x14834004120924180a520c0111c4008d0900c413198101d670984a02846010272900308809428c93b9a601c2c72d003212708924080e9020ca29406531074a1cb0a04628c234356209507208066b983019b03886e6a4a31110730c4648c070b1cd1890172883101cf30c46520e1105cd62d0b4a0c01b1420980f59c814bd670112a48d661292261c7061825545aa100c81882c3a06202cc438ca2094c220c0040d81128c349c01524a440c49389460824f72c69386306b04a301cd60c4b0822e4946201c316a883104c0 6 13 4 5
def J_o := Q_o C_o.toArray
def X_o := dagCheckNodeFastBin M_5 G_o P_o J_o 307 0 S_o V_o L_o
theorem R_o : RootOK 32 M_5 G_o J_o 307 S_o V_o L_o E_o N_5 8 := ofRR Q_o
theorem T_o_0 : Rk 0 128 X_o := ofRk Q_o 0 128
theorem T_o_1 : Rk 128 128 X_o := ofRk Q_o 128 128
theorem T_o_2 : Rk 256 51 X_o := ofRk Q_o 256 51
theorem Y_o : Rk 0 307 X_o := (tM 0 256 51 X_o (tM 0 128 128 X_o T_o_0 T_o_1) T_o_2)
theorem K_o : KnownBin C_o := (eK H_g (eK H_p (eK H_i (eK H_q (eK H_r (eK H_s (eK H_t (eK H_e (eK H_k (eK H_f (eK H_u (eK H_v (eK H_w (eK H_x (eK H_y (eK H_z (eK H_10 (eK H_11 (eK H_12 nilK)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_o : Bnd F_o := mkDagLower P_o J_o 0 A_o K_o Y_o R_o nbMem
def G_13 : Word := 0xfffffffafffceac0
def F_14 := sF 0xc0c00000c0c G_13 [0,3,5] 4
theorem H_14 : Bnd F_14 := dSB [f1,s13,s25,s45] H_0
def F_15 := sF 0x11001100110011 G_13 [2,4,5] 4
theorem H_15 : Bnd F_15 := dSB [s02,s14,s25,s35] H_0
def F_16 := sF 0x30300000303 G_13 [0,3,5] 4
theorem H_16 : Bnd F_16 := dSB [s13,s25,s45] H_0
def F_17 := sF 0x101010101010101 G_13 [3,4,5] 4
theorem H_17 : Bnd F_17 := dSB [s03,s14,s25] H_0
def F_18 := sF 0xff00ff00ff00ff G_13 [0,1,2,4,5] 7
theorem H_18 : Bnd F_18 := dSB [s34,s45] H_9
def F_19 := sF 0xf0f0f0f0f0f0f0f G_13 [0,1,3,4,5] 7
theorem H_19 : Bnd F_19 := dSB [s01,s23,s35] H_9
def F_1a := sF 0xffff0000ffff G_13 [0,1,2,3,5] 7
theorem H_1a : Bnd F_1a := dSB [s01,s23,s45] H_b
def F_1b := sF 0xf0f0000f0f0 G_13 [0,1,2,3] 6
theorem H_1b : Bnd F_1b := dSB [f5,s02,s12,s23] H_i
def F_1c := sF 0xffff00 G_13 [0,1,2,3] 6
theorem H_1c : Bnd F_1c := dSB [f4,s03] H_i
def F_1d := sF 0x3333333333333333 G_13 [0,2,3,4,5] 7
theorem H_1d : Bnd F_1d := dSB [s12,s24,s45] H_l
def F_1e := sF 0x5555555555555555 G_13 [1,2,3,4,5] 7
theorem H_1e : Bnd F_1e := dSB [s01,s13,s25,s35] H_l
def F_1f := sF 0x6666666666666666 G_13 [0,2,3,4,5] 9
theorem H_1f : Bnd F_1f := dSB [f1,s12,s24,s45] H_o
def F_1g := sF 0x9000900090009 G_13 [0,4,5] 4
theorem H_1g : Bnd F_1g := dSB [f1,s14,s25,s34,s45] H_0
def F_13 : Bound := (M_6,W_6,10,G_13)
def E_13 := unpackWitnesses W_6 [4616,265220,527362,791041,1057794,1327617]
def C_13 : List Bound := [F_d,F_c,F_14,F_15,F_16,F_17,F_b,F_18,F_19,F_1a,F_1b,F_1c,F_1d,F_1e,F_f,F_1f,F_1g]
def P_13 := unpP 6 60 0x4d0c91070303141490470874612928863061468924492860060c64718b243083032c31c8aa8a62aa29a8288242282184594554538a316515541841441282112411414d28e30e30d0e30d30cb0c714728b061092049086106209
def D_13 : Nat := 0x572a6813b415e2824d0d12b289434499a2940f684724238b01a500d49c624230149208c94a643431d2c8e0f866862a5915288a0fc56822150101f0914c36841a530d21861b0368611500899040fc207c12530521828cc10a60849042182104106608230409820fc0
def L_13 := extLB 6 17 D_13 0x30100000bc40000000000000000000000000000000000000b840000000002d1a5000a066290a2200000809f1749c161153414b506801 0x2c10000000000002b1000000000000000000000000000291002a10029100000a066294623001f3785d1000007040046d013c400348003048402000 0xbd305f20284c172a0b07c5b20a748950f9a66c4c98291f33ca09d40441e250fd207b5143bcb4db5869a835d31c294e048cf0b26c512e20930c478274a43b52896508724435229d304d90a609f2c4e93a9cad0e32b3155388a8c750e12670d23 10 4 10 4 10 6 1
def S_13 := stOf M_6 N_6 64 9 49 6 17 D_13
def V_13 := dagMoves ([([s01,s23,s45],pX 0xfa54c1,pX 0xfa54c1)] : List (DagMoveRecord 256))
theorem A_13 : MvOK M_6 G_13 V_13 := dM (by decide +kernel)
def Q_13 (c : Array Bound) : Nat → List Bound := palB c 0x2a007820f53def5812c729ca5394a4a98e2396d51d2a4b5c26a0e730465 0x632be965a9b4d68ed059db3565eca59139a825026404800 0x51894b03c25190481a42500462029c250cab0104082d4a5a462031661900c584c2020c22814f6b12839a051882b4016a498811016a2c1071880d5082b4a060 5 11 4 5
def J_13 := Q_13 C_13.toArray
def X_13 := dagCheckNodeFastBin M_6 G_13 P_13 J_13 49 0 S_13 V_13 L_13
theorem R_13 : RootOK 64 M_6 G_13 J_13 49 S_13 V_13 L_13 E_13 N_6 9 := ofRR Q_13
theorem Y_13 : Rk 0 49 X_13 := ofRk Q_13 0 49
theorem K_13 : KnownBin C_13 := (eK H_d (eK H_c (eK H_14 (eK H_15 (eK H_16 (eK H_17 (eK H_b (eK H_18 (eK H_19 (eK H_1a (eK H_1b (eK H_1c (eK H_1d (eK H_1e (eK H_f (eK H_1f (eK H_1g nilK)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_13 : Bnd F_13 := mkDagLower P_13 J_13 0 A_13 K_13 Y_13 R_13 nbMem
def G_1h : Word := 0xfffefee8
def F_1i := sF 0xff00ff G_1h [0,1,2,4] 7
theorem H_1i : Bnd F_1i := dSB [s34] H_4
def F_1j := sF 0xf0f0f0f G_1h [0,1,3,4] 7
theorem H_1j : Bnd F_1j := dSB [s23,s34] H_4
def F_1k := sF 0x33333333 G_1h [0,2,3,4] 7
theorem H_1k : Bnd F_1k := dSB [s12,s23,s34] H_4
def F_1l := sF 0xf000f G_1h [0,1,4] 4
theorem H_1l : Bnd F_1l := dSB [s24,s34] H_0
def F_1m := sF 0x330033 G_1h [0,2,4] 4
theorem H_1m : Bnd F_1m := dSB [s12,s24,s34] H_0
def F_1n := sF 0x11111111 G_1h [2,3,4] 4
theorem H_1n : Bnd F_1n := dSB [s02,s13,s24,s34] H_0
def F_1h : Bound := (M_5,W_5,10,G_1h)
def E_1h := unpackWitnesses W_5 [1538,263681,526849,791041,1057281]
def C_1h : List Bound := [F_0,F_1i,F_1j,F_1k,F_4,F_5,F_1l,F_8,F_1m,F_p,F_1n]
def P_1h := unpP 5 60 0x865198549586a1346853858112590d870332351c0490b1590e12c3523809270140ac871684e028470e42d09c050600c018034621885212844942310c429091484a11886214310a42508c43
def D_1h : Nat := 0x1a44a68112283d690d9a8358a0d12733060ca282a684a498284809ca8234a0800e1b0a868161903865a9176805da1966905629146bc51a9148a44d2f132a44ca0130bc4e28116a04628102a03c360e0583a290c4a431200c2bc30a90c2a02daf0a6a428290a0d82416092a4202f080ba202e080aa20290803a201c878a61921064601a298549c1421058a41129042a4102f040a41229832840c278309c0c21830840da182264081f02066081902026040f80
def L_1h := extLB 7 18 D_1h 0x271000000000000269000000000000000984000000000000002599464990639000000000000000002318a621864000000084400002090000000000805f97a800769d1725b3634005e9715a55a001354a513408cf304ab24c6d0f81502401 0x1fa10000000000000fc0fd0800000000000000000000007c87d0bd88e34ef17704000db0ec0f5c3aa2d1200000000000000000000000cc2e41308d821be18000000000bd0800000176200000000016c5b220002c4348d995c3c9f92f827b0bc0ddc2ea2731390595ac055d1ad0d5c6a2639c153c9883e716484b4012000 0x27140126b40066a40026940a6005c8233409e3250620a303229408a2850824b4e8233427e4a4e7e32426e494e6e314266484e663042722a50222a40620a306e29501e29405e09306628501628405a08301202344a59500659404658500258404a515046505012023802525c0249507e21400241307e21409a205006394e7e214202384e7a20420a3350121b40023250061a408a0850522b500a2b40061a4046195006224e061a4202214e02194246104e4608420a22304e1b500a1b40461a500a12502a0c500a0b50a6005c41f84c11f83c05f82c01f81ca6005c42004c12003c06002c05f03c75e36025e35081534069e26019e2507d524001d2309149603149505cf94089486029485058f84019e4527daa5e7d52523582312142306da95e6d51521d814131414065985e65485271924e717a4371424221923e217a332142326d914e6d79436d41421d913e1d79331d413265904e65784365404215903e15783315403245c26c01c25c01b24c49a96005a9507d394045a86001a85079384049a15245a05279385205835001825001715001685c11014c41005c056a5041005005583c555360115350113340495260055250053240455160015150013140a4f86040f85001184c00d040094b5209434045105e44f85201284d112b50052a5040c85040cb4d11125205115240c95c11004c05003c40fc5210fb5204fa5240c84d10c83d04c82d84bd6280bc6280a36e80636268ba622cb2500cb2403c8a32205a3064b96228b15008b1403889321c593064a06e64606214885140585000884110584038c03e3868320068310038304cb35208b34244b2526c915e6c81536c59521c914e1c81431c594264905e64805364585214904e148043145842449a5e489152049142449052448c6248836204835244826244796244706e446862545b52105b42485a52045a4244595244505f44485e444053443852583453443353682a52182a42042a3264295214294264205e64185364105214204e141843141042a00b43940a43380a338c09432c09330c0923880843280833080823 10 3 13 5 11 7 6
def S_1h := stOf M_5 N_5 32 9 79 7 18 D_1h
def V_1h := dagMoves ([U_9,U_2,([s24,s34],pX 0xfab508,pX 0xfaa8c8),([s23,s34],pX 0xfaa8c8,pX 0xfab508),U_0,U_1,U_8,([s14,s24,s34],pX 0xfab460,pX 0xfa98d0),([s13,s23,s34],pX 0xfaa858,pX 0xfab310),([s12,s23],pX 0xfac2d0,pX 0xfac458),([s12,s24,s34],pX 0xfab310,pX 0xfaa858),([s13],pX 0xfac298,pX 0xfac298),([s14,s34],pX 0xfab2a0,pX 0xfa9898),([s13,s24],pX 0xfaa318,pX 0xfaa318),([s14,s23,s34],pX 0xfaa2e0,pX 0xfa9518),([s12,s23,s34],pX 0xfa98d0,pX 0xfab460),U_6,([s01,s34],pX 0xfab881,pX 0xfab881),U_5,([s01,s24,s34],pX 0xfab501,pX 0xfaa8c1),([s01,s23,s34],pX 0xfaa8c1,pX 0xfab501),([s02,s12],pX 0xfac642,pX 0xfac611),([s03,s13,s23],pX 0xfac443,pX 0xfac0d1),([s04,s14,s24,s34],pX 0xfab444,pX 0xfa88d1),U_3,([s01,s12,s34],pX 0xfab811,pX 0xfab842),U_4,([s01,s14,s24,s34],pX 0xfab421,pX 0xfa98c2),([s01,s13,s23,s34],pX 0xfaa819,pX 0xfab302),U_7,([s02,s14,s34],pX 0xfab222,pX 0xfa981a),([s03,s14,s23,s34],pX 0xfaa223,pX 0xfa911a),([s03,s14,s23],pX 0xfa9423,pX 0xfa90e2),([s01,s12,s23],pX 0xfac0d1,pX 0xfac443),([s01,s12,s24,s34],pX 0xfab111,pX 0xfaa843),([s01,s13],pX 0xfac099,pX 0xfac283),([s01,s13,s24],pX 0xfaa119,pX 0xfaa303),([s02,s13,s23],pX 0xfac05a,pX 0xfac213),([s02,s14,s24,s34],pX 0xfab062,pX 0xfa9813),([s02,s13,s24,s34],pX 0xfa911a,pX 0xfaa223),([s01,s12,s23,s34],pX 0xfa88d1,pX 0xfab444)] : List (DagMoveRecord 256))
theorem A_1h : MvOK M_5 G_1h V_1h := dM (by decide +kernel)
def Q_1h (c : Array Bound) : Nat → List Bound := palB c 0xb00ba00900a0a009a0960a00990809689a98060a9aaa08a0a0008a5727486686a7664a43542144 0x804e99a32e650c898e31661ee21c04000 0x60063971a39850a19230a853206521037350210732419704321165732065073421 4 11 4 4
def J_1h := Q_1h C_1h.toArray
def X_1h := dagCheckNodeFastBin M_5 G_1h P_1h J_1h 79 0 S_1h V_1h L_1h
theorem R_1h : RootOK 32 M_5 G_1h J_1h 79 S_1h V_1h L_1h E_1h N_5 9 := ofRR Q_1h
theorem Y_1h : Rk 0 79 X_1h := ofRk Q_1h 0 79
theorem K_1h : KnownBin C_1h := (eK H_0 (eK H_1i (eK H_1j (eK H_1k (eK H_4 (eK H_5 (eK H_1l (eK H_8 (eK H_1m (eK H_p (eK H_1n nilK)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1h : Bnd F_1h := mkDagLower P_1h J_1h 0 A_1h K_1h Y_1h R_1h nbMem
def G_1o : Word := 0xfffffffafffafcc0
def F_1p := sF 0x9999999999999999 G_1o [0,2,3,4,5] 10
theorem H_1p : Bnd F_1p := dSB [f1,s12,s23,s34,s45] H_1h
def F_1o : Bound := (M_6,W_6,10,G_1o)
def E_1o := unpackWitnesses W_6 [8720,265220,527362,791554,1057281,1327617]
def C_1o : List Bound := [F_1p]
def P_1o := unpP 6 60 0xf301804d04b1070b225100c00a08707188a88604714603048a4860060c64b28b28aa8a643083082882426925949a49622821841841416515514d24d24b8a312411410c20c20a8210e30d30cb0c714749306105108a086106411
def D_1o : Nat := 0x0
def L_1o := extLB 1 2 D_1o 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_1o := stOf M_6 N_6 64 9 0 1 2 D_1o
def V_1o := dagMoves ([] : List (DagMoveRecord 256))
theorem A_1o : MvOK M_6 G_1o V_1o := dM (by decide +kernel)
def Q_1o (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_1o := Q_1o C_1o.toArray
def X_1o := dagCheckNodeFastBin M_6 G_1o P_1o J_1o 0 0 S_1o V_1o L_1o
theorem R_1o : RootOK 64 M_6 G_1o J_1o 0 S_1o V_1o L_1o E_1o N_6 9 := ofRR Q_1o
theorem Y_1o : Rk 0 0 X_1o := rfl
theorem K_1o : KnownBin C_1o := (eK H_1p nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1o : Bnd F_1o := mkDagLower P_1o J_1o 0 A_1o K_1o Y_1o R_1o nbMem
def G_1q : Word := 0xfffffefefefafc00
def F_1r := sF 0x44441111 G_1q [1,2,3] 4
theorem H_1r : Bnd F_1r := dSB [f4,s01,s12,s23] H_0
def F_1s := sF 0x300030003000300 G_1q [0,4,5] 4
theorem H_1s : Bnd F_1s := dSB [f3,s14,s25,s34,s45] H_0
def F_1t := sF 0xf0f0f0f0f0f0f0f G_1q [0,1,3,4,5] 7
theorem H_1t : Bnd F_1t := dSB [s03,s13,s24,s45] H_b
def F_1u := sF 0xa0500000a05 G_1q [0,1,5] 4
theorem H_1u : Bnd F_1u := dSB [f3,s25,s35,s45] H_0
def F_1v := sF 0x3333333333333333 G_1q [0,2,3,4,5] 7
theorem H_1v : Bnd F_1v := dSB [s03,s13,s24,s35] H_9
def F_1w := sF 0x221100002211 G_1q [0,2,5] 4
theorem H_1w : Bnd F_1w := dSB [f3,s12,s25,s35,s45] H_0
def F_1x := sF 0xcccc3333cccc3333 G_1q [0,1,2,3,5] 7
theorem H_1x : Bnd F_1x := dSB [f4,s13,s35,s45] H_l
def F_1q : Bound := (M_6,W_6,9,G_1q)
def E_1q := unpackWitnesses W_6 [8720,267272,530440,791554,1057281,1327617]
def C_1q : List Bound := [F_15,F_1r,F_1s,F_1t,F_1u,F_1v,F_1w,F_1x]
def P_1q := unpP 6 60 0x20b07105900ca0a08b0302511cb60a24a4a248a18a00a0ca6384b2430a382698301e725949aa2c1a61d71cf82416519618e61ca2aa2912415514d4968228210e311410c41461a6190a20d30cb24d24b49306105108a20c20a411
def D_1q : Nat := 0x251e2d944c13052e042e8c0d0d8c0b2b032a2da92b294c284be64a664c44272426240dc403c44c0348034dc24c422dc22c42272226220dc20da20d820ca20c422be12a610be10a610521042103e1036102e1026107e0
def L_1q := extLB 5 16 D_1q 0x2a10000000000000000000000291a04000000000262946418c621809f1001d200185588bb06801 0x81c9bab1a9000000000000810000a1990000918900000081006b45392a1a0a010000000000 0x2a2612564a408485b28261496ca0b04e1b260d9206c8436bc0855022f8617418b80a5404258114c0924488b044d92b4491b44ad0246c12e 10 4 8 3 11 6 0
def S_1q := stOf M_6 N_6 64 8 43 5 16 D_1q
def V_1q := dagMoves ([] : List (DagMoveRecord 256))
theorem A_1q : MvOK M_6 G_1q V_1q := dM (by decide +kernel)
def Q_1q (c : Array Bound) : Nat → List Bound := palB c 0x8200046e49241180d245a4c9 0x9266360600 0x21f444b1066a18b 3 8 3 3
def J_1q := Q_1q C_1q.toArray
def X_1q := dagCheckNodeFastBin M_6 G_1q P_1q J_1q 43 0 S_1q V_1q L_1q
theorem R_1q : RootOK 64 M_6 G_1q J_1q 43 S_1q V_1q L_1q E_1q N_6 8 := ofRR Q_1q
theorem Y_1q : Rk 0 43 X_1q := ofRk Q_1q 0 43
theorem K_1q : KnownBin C_1q := (eK H_15 (eK H_1r (eK H_1s (eK H_1t (eK H_1u (eK H_1v (eK H_1w (eK H_1x nilK))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1q : Bnd F_1q := mkDagLower P_1q J_1q 0 A_1q K_1q Y_1q R_1q nbMem
def G_1y : Word := 0xfffffed4
def F_1y : Bound := (M_5,W_5,7,G_1y)
def E_1y := unpackWitnesses W_5 [1027,263168,526336,791041,1056768]
def C_1y : List Bound := [F_i]
def P_1y := unpP 5 60 0x28919468b42dc720cc11470120c0771c50d0d4af2b0144390b2c42b1a8bd1bc0a0247b0b4692983903027198182a4060911041102089182d4732b50c429090c46b19ca7290100a40400862
def D_1y : Nat := 0x0
def L_1y := extLB 1 2 D_1y 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_1y := stOf M_5 N_5 32 6 0 1 2 D_1y
def V_1y := dagMoves ([] : List (DagMoveRecord 256))
theorem A_1y : MvOK M_5 G_1y V_1y := dM (by decide +kernel)
def Q_1y (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_1y := Q_1y C_1y.toArray
def X_1y := dagCheckNodeFastBin M_5 G_1y P_1y J_1y 0 0 S_1y V_1y L_1y
theorem R_1y : RootOK 32 M_5 G_1y J_1y 0 S_1y V_1y L_1y E_1y N_5 6 := ofRR Q_1y
theorem Y_1y : Rk 0 0 X_1y := rfl
theorem K_1y : KnownBin C_1y := (eK H_i nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1y : Bnd F_1y := mkDagLower P_1y J_1y 0 A_1y K_1y Y_1y R_1y nbMem
def G_1z : Word := 0xfffffffcfefafc00
def F_20 := sF 0xa0a00000a0a G_1z [1,3,5] 4
theorem H_20 : Bnd F_20 := dSB [f0,s01,s13,s25,s45] H_0
def F_21 := sF 0x222200002222 G_1z [2,3,5] 4
theorem H_21 : Bnd F_21 := dSB [f0,s02,s13,s25,s35,s45] H_0
def F_22 := sF 0x2211221122112211 G_1z [0,2,4,5] 7
theorem H_22 : Bnd F_22 := dSB [f3,s12,s24,s35] H_4
def F_23 := sF 0xf0f0f0f0f0f0f0f G_1z [0,1,3,4,5] 7
theorem H_23 : Bnd F_23 := dSB [s23,s34,s45] H_b
def F_24 := sF 0x4444111144441111 G_1z [1,2,3,5] 7
theorem H_24 : Bnd F_24 := dSB [f4,s01,s12,s23,s35,s45] H_4
def F_25 := sF 0x22112211 G_1z [0,2,4] 4
theorem H_25 : Bnd F_25 := dSB [f3,s12,s24,s34] H_0
def F_26 := sF 0xffffffff0000 G_1z [0,1,2,3,4] 7
theorem H_26 : Bnd F_26 := dSB [f5,s04,s23,s34] H_1y
def F_1z : Bound := (M_6,W_6,9,G_1z)
def E_1z := unpackWitnesses W_6 [8720,267272,530440,791554,1057281,1328130]
def C_1z : List Bound := [F_20,F_21,F_15,F_22,F_23,F_24,F_25,F_26]
def P_1z := unpP 6 60 0x20b62805900c04b08b4a22511cb60a24a85148a18a00a0ca6384b243087186926983082822825949a8651e71d71cf8241a619618e61c86316515514d49682212411410c41461a6190e30d30cb24d24b4930a205108a20c20a411
def D_1z : Nat := 0x99395d997205975b512949b4e313174c5c34f895d148c45110bc423107c43f0
def L_1z := extLB 4 14 D_1z 0x890000000081797100006244390e01 0xd000061000000 0x85c6af5a3531 8 3 4 2 7 5 0
def S_1z := stOf M_6 N_6 64 8 18 4 14 D_1z
def V_1z := dagMoves ([] : List (DagMoveRecord 256))
theorem A_1z : MvOK M_6 G_1z V_1z := dM (by decide +kernel)
def Q_1z (c : Array Bound) : Nat → List Bound := palB c 0xdb6dc6d2499 0x8364360600 0xd42b07f08bd710 3 8 3 3
def J_1z := Q_1z C_1z.toArray
def X_1z := dagCheckNodeFastBin M_6 G_1z P_1z J_1z 18 0 S_1z V_1z L_1z
theorem R_1z : RootOK 64 M_6 G_1z J_1z 18 S_1z V_1z L_1z E_1z N_6 8 := ofRR Q_1z
theorem Y_1z : Rk 0 18 X_1z := ofRk Q_1z 0 18
theorem K_1z : KnownBin C_1z := (eK H_20 (eK H_21 (eK H_15 (eK H_22 (eK H_23 (eK H_24 (eK H_25 (eK H_26 nilK))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_1z : Bnd F_1z := mkDagLower P_1z J_1z 0 A_1z K_1z Y_1z R_1z nbMem
def G_27 : Word := 0xfffffffeffeefac0
def F_28 := sF 0x5500000055 G_27 [1,2,5] 4
theorem H_28 : Bnd F_28 := dSB [s01,s12,s25,s35,s45] H_0
def F_29 := sF 0x111100001111 G_27 [2,3,5] 4
theorem H_29 : Bnd F_29 := dSB [s02,s13,s25,s35,s45] H_0
def F_2a := sF 0x303030303030303 G_27 [0,3,4,5] 7
theorem H_2a : Bnd F_2a := dSB [s13,s24,s35,s45] H_4
def F_2b := sF 0x5000500050005 G_27 [1,4,5] 4
theorem H_2b : Bnd F_2b := dSB [s01,s14,s25,s34,s45] H_0
def F_2c := sF 0x999900009999 G_27 [0,2,3,5] 7
theorem H_2c : Bnd F_2c := dSB [f1,s12,s23,s35,s45] H_4
def F_2d := sF 0x55000000aa G_27 [0,1,2] 4
theorem H_2d : Bnd F_2d := dSB [f5] H_g
def F_2e := sF 0x3333cccc G_27 [0,1,2,3] 6
theorem H_2e : Bnd F_2e := dSB [f4,s01,s23] H_i
def F_2f := sF 0x9999 G_27 [0,2,3] 4
theorem H_2f : Bnd F_2f := dSB [f1,s12,s23] H_0
def F_2g := sF 0xff00ff0 G_27 [0,1,2,4] 6
theorem H_2g : Bnd F_2g := dSB [f3,s02,s12,s24,s34] H_i
def F_2h := sF 0xa500a500a500a5 G_27 [0,1,4,5] 7
theorem H_2h : Bnd F_2h := dSB [f2,s24,s35] H_4
def F_2i := sF 0xa500a5 G_27 [0,1,4] 4
theorem H_2i : Bnd F_2i := dSB [f2,s24,s34] H_0
def F_2j := sF 0x30000300300003 G_27 [0,2,5] 4
theorem H_2j : Bnd F_2j := dSB [f4,s12,s25,s35,s45] H_0
def F_27 : Bound := (M_6,W_6,10,G_27)
def E_27 := unpackWitnesses W_6 [4616,265220,527362,791041,1057281,1327617]
def C_27 : List Bound := [F_28,F_29,F_2a,F_2b,F_p,F_2c,F_2d,F_16,F_2e,F_2f,F_2g,F_2h,F_2i,F_2j]
def P_27 := unpP 6 60 0x4b0090b205904d0c910707101800c04708703029214950614652450c2860060c65344302aa83082822829a51c16521841882482282112415514d28e5165150e30d310c20c4124110a20920cb0c714728b061051049086106209
def D_27 : Nat := 0x1a078681d52671499bda0654d1792c5e8a175a0dc4d161a4d64b559a8558a14d26532514e28520b9482652279352648499189f45265141f45251109f432650d28be8a0f1a03a8a0d12033680c92031266b814ad032b2282b8a2a9b52a2dca8a72a278aa28a96d4a531290dca42ea90b8a42729680a017a8046a12c262b299b4214c2841721480809f1f0647da81d27c6c991b07c6da0994a665a8182605db8166a059301548054a0146a04da0134804918126a0401e102803a300d6a0343e0d48030368c0d8300c8b682252d092a624998903e24098948020ac872621c0f062c01534844c211208405c11a8832dc0c9f030c40da8824c409200246408b7022c608b10227c0899822640837020c608310207c08198206408ad812a6049881246042f810b6042b810a6040f81026041f80
def L_27 := extLB 7 18 D_27 0x10c10000002142000000000210200083080000000000000000000000000000208200000000000000000004009fc2fc10000000000fa10003d89e82000771ba0c0000000000001cc20000000000000e410003885b86da16b100000000000003504000d2100034040000000000000000ce1660b2859020000003185882c21600ad9550ea2300027880000000000001306961491000120200045180010c48414109f88f447813a11c080006c20001a84c865e32e08000a0c4e125112048c23e41b205c0054001 0x9319120000000009018f10000008e18d10000008c18b10000000000000000000000000000000008a10000000008910008548320008127f27c37a20000000007827717257117010000000006f10000000000000006d26b26a16646510000000000000000000000000000000000000000006416310006216110006015795435130004f24c34a24914810000004714524234113f20000000003963722da2b20002a10000002912810000000000000002712522231c618413500012106c051000005000 0x4324043240c204042a40431284284c42b4042140419404104d369303cb503f95c3f13cb80504096c401343c2403ba303ba32b90323b350b79503d04c3e86c3d85c3d3413aa323a240bc83fbb0333c82f3b02332811b6040b594035140381503614037a5035a4037150349413414033841328403516033b503306c3205db23503124029a40b023230141a2041af83fad033220212f81f2d013270512f01f2c81326861218312c02129342a384228b42a494ea3142a103118811282402082027350201311f1301f9311e9302583c1b0212414c9e04022250212409d9419c9401a04198840201611f1602095e1f9531e9521e13e1d9331c9321b8531a83e19833188321d1311c1301b13c9dc609cb5098b501624011061108610c8210701113a321285f100538f03f8d0330c02193b508b8310b821058111256e9325992a418b0220b01291a609136990b61903518d93e8a9338a1320d92e0a9230a1228f83e8703207022898328525b84a53842418102f80823 13 5 12 4 11 8 1
def S_27 := stOf M_6 N_6 64 9 135 7 18 D_27
def V_27 := dagMoves ([U_1] : List (DagMoveRecord 256))
theorem A_27 : MvOK M_6 G_27 V_27 := dM (by decide +kernel)
def Q_27 (c : Array Bound) : Nat → List Bound := palB c 0x2800528000000000140544005014090000549405014a7c2465294a1c61084250329d089e40546100380973dd0834ec8408c5290f8018a53d2d2a1216c131835a76ae30819645c16180c6d7b56c1ad64440e20944a 0x315bb6c5a5a668da06759b461956498f6318961983601800 0x40837864da90541c67d20d83740470216742c90d694200b52d4a8704932a0407216a7d8205643705a79027c9420b9540262a407 5 10 3 4
def J_27 := Q_27 C_27.toArray
def X_27 := dagCheckNodeFastBin M_6 G_27 P_27 J_27 135 0 S_27 V_27 L_27
theorem R_27 : RootOK 64 M_6 G_27 J_27 135 S_27 V_27 L_27 E_27 N_6 9 := ofRR Q_27
theorem T_27_0 : Rk 0 128 X_27 := ofRk Q_27 0 128
theorem T_27_1 : Rk 128 7 X_27 := ofRk Q_27 128 7
theorem Y_27 : Rk 0 135 X_27 := (tM 0 128 7 X_27 T_27_0 T_27_1)
theorem K_27 : KnownBin C_27 := (eK H_28 (eK H_29 (eK H_2a (eK H_2b (eK H_p (eK H_2c (eK H_2d (eK H_16 (eK H_2e (eK H_2f (eK H_2g (eK H_2h (eK H_2i (eK H_2j nilK))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_27 : Bnd F_27 := mkDagLower P_27 J_27 0 A_27 K_27 Y_27 R_27 nbMem
def G_2k : Word := 0xfffefcc0
def F_2k : Bound := (M_5,W_5,8,G_2k)
def E_2k := unpackWitnesses W_5 [8720,265220,527362,791554,1057281]
def C_2k : List Bound := [F_8]
def P_2k := unpP 5 60 0x470124b0771c4ac1592f42cbd0d4af12c9c0510e4a87b2c48e1a85a1bc2b21c391380a11c180b427299310300619939460b586214848942b52d4ac732310c428521ac6729c311284621a11
def D_2k : Nat := 0x0
def L_2k := extLB 1 2 D_2k 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_2k := stOf M_5 N_5 32 7 0 1 2 D_2k
def V_2k := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2k : MvOK M_5 G_2k V_2k := dM (by decide +kernel)
def Q_2k (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_2k := Q_2k C_2k.toArray
def X_2k := dagCheckNodeFastBin M_5 G_2k P_2k J_2k 0 0 S_2k V_2k L_2k
theorem R_2k : RootOK 32 M_5 G_2k J_2k 0 S_2k V_2k L_2k E_2k N_5 7 := ofRR Q_2k
theorem Y_2k : Rk 0 0 X_2k := rfl
theorem K_2k : KnownBin C_2k := (eK H_8 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2k : Bnd F_2k := mkDagLower P_2k J_2k 0 A_2k K_2k Y_2k R_2k nbMem
def G_2l : Word := 0x76
def F_2l : Bound := (M_3,W_3,4,G_2l)
def E_2l := unpackWitnesses W_3 [512,262659,526336]
def C_2l : List Bound := []
def P_2l := unpP 3 15 0x1c78615df39ebdf82684641
def D_2l : Nat := 0x316c77188bc52238
def L_2l := extLB 3 9 D_2l 0xc40a40301 0x0 0x0 6 3 0 0 1 1 0
def S_2l := stOf M_3 N_3 8 3 7 3 9 D_2l
def V_2l := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2l : MvOK M_3 G_2l V_2l := dM (by decide +kernel)
def Q_2l (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_2l := Q_2l C_2l.toArray
def X_2l := dagCheckNodeFastBin M_3 G_2l P_2l J_2l 7 0 S_2l V_2l L_2l
theorem R_2l : RootOK 8 M_3 G_2l J_2l 7 S_2l V_2l L_2l E_2l N_3 3 := ofRR Q_2l
theorem Y_2l : Rk 0 7 X_2l := ofRk Q_2l 0 7
theorem K_2l : KnownBin C_2l := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2l : Bnd F_2l := mkDagLower P_2l J_2l 0 A_2l K_2l Y_2l R_2l nbMem
def G_2m : Word := 0xfed0
def F_2m : Bound := (M_4,W_4,5,G_2m)
def E_2m := unpackWitnesses W_4 [2053,265733,526336,791041]
def C_2m : List Bound := [F_j]
def P_2m := unpP 4 54 0x8f2f5e3e0d1c1f0b0e1a3d292c075b1686348d5c5f8b8e2b3f1b3a2e0a091d39270c17565906368424145d8c3b372a268a8919045754
def D_2m : Nat := 0x1e
def L_2m := extLB 1 5 D_2m 0x1 0x0 0x0 1 1 0 0 1 1 0
def S_2m := stOf M_4 N_4 16 4 1 1 5 D_2m
def V_2m := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2m : MvOK M_4 G_2m V_2m := dM (by decide +kernel)
def Q_2m (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_2m := Q_2m C_2m.toArray
def X_2m := dagCheckNodeFastBin M_4 G_2m P_2m J_2m 1 0 S_2m V_2m L_2m
theorem R_2m : RootOK 16 M_4 G_2m J_2m 1 S_2m V_2m L_2m E_2m N_4 4 := ofRR Q_2m
theorem Y_2m : Rk 0 1 X_2m := ofRk Q_2m 0 1
theorem K_2m : KnownBin C_2m := (eK H_j nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2m : Bnd F_2m := mkDagLower P_2m J_2m 0 A_2m K_2m Y_2m R_2m nbMem
def G_2n : Word := 0xfffefc50
def F_2o := sF 0x5050505 G_2n [1,3,4] 4
theorem H_2o : Bnd F_2o := dSB [s01,s13,s24] H_0
def F_2p := sF 0x330033 G_2n [0,2,4] 3
theorem H_2p : Bnd F_2p := dSB [s12,s24,s34] H_h
def F_2q := sF 0xf00f0 G_2n [0,1,2] 4
theorem H_2q : Bnd F_2q := dSB [f4,s12] H_2l
def F_2r := sF 0xa050a05 G_2n [0,1,4] 4
theorem H_2r : Bnd F_2r := dSB [f3,s24,s34] H_0
def F_2s := sF 0x33333333 G_2n [0,2,3,4] 5
theorem H_2s : Bnd F_2s := dSB [s13,s34] H_2m
def F_2t := sF 0x6666 G_2n [0,2,3] 4
theorem H_2t : Bnd F_2t := dSB [f1,s12,s23] H_g
def F_2u := sF 0x5050a0a G_2n [0,1,3] 4
theorem H_2u : Bnd F_2u := dSB [f4,s23] H_g
def F_2v := sF 0x11112222 G_2n [0,2,3] 4
theorem H_2v : Bnd F_2v := dSB [f4,s12,s23] H_g
def F_2n : Bound := (M_5,W_5,8,G_2n)
def E_2n := unpackWitnesses W_5 [2053,267272,526336,791554,1057281]
def C_2n : List Bound := [F_2o,F_2p,F_2q,F_2r,F_2s,F_2t,F_2u,F_v,F_2v,F_f]
def P_2n := unpP 5 60 0x50124b0f31c4ac2c52f42cff1bcaf12cbd1390e4a87b0b4ed1a85a0302b298393ac0a1981881006391314104409139460f7862142d4ef4b4732b50c84a111486b1192b3983112804428a4
def D_2n : Nat := 0x20bc0616a0c2a81a492409046120d02101e3e0307c468f64f1e0983c02c77048ee8e1c11d37a366f278da061b40a36c506b4a0d0901a02e33b4062098bc8e9711b2e4505b680b094154a62aa50534a09cd01212c23a5044298888c109a09c026386806ed00d11c193402e2805c4c4b41a160342b47852d2499a09312a2624c4c9708da01115021298429408120101501f4a0385246ca08db401a4a03413065200c139172522a0a454978a12b1424e2848c50178a02b1404e2808c50248992e128a222538440c88b491068620d0440a7881431027e204cc400f8801b1002e2004c422907b5e0f6b81e9043d1c878390f6821c970341486b420c6801894430a7061420c03218d242ca8859490b4a2140b8292084959092a212534249c84b41084b21094421208405e0807c100b8212703951072520ed00182e03349056820a96415288295e0529c0a10815a082252044a0088c8102f0205c0407c0807811a081a52034a0069000d1901a300369204d04092f01259024a40494409280124e02484048f809190114e02284044f8082f0104e0209a041300822810420207c04d0c051c80a33014620253c04a48094301282024fc04998092f012460213c04218083f01066020bc04118081f010360205c04098081f00
def L_2n := extLB 8 19 D_2n 0x1881000000000000000000030c20000000000000000000000000000000061040000000000000000000000000000000000000000000000000000000000000000000000000060840017e20000000000000000000000000000000000017c100000000000000000000001782bb08000001722b71000000000000000000016c1b410002c46000b0080000015c2ad0800000000000056040000000005584001522a8080000014e10000002944000a40800000000000051840000000000000001441a1080000013e20004f04000000000000000000000000000013829b080000013410004c840000000004b8a5832a194080024c200000047900000008e0c6862c512288080000010e1851418a0830218008001f84ec8750ba05c46ccb6032f85744ae6541a90934a8c7431a088e8e6482c30bd406c001 0x3c1800000000000000000000000000000000771ec2000000000000000000000000000000000000000000000000000000000000000000003a8800000000000000000000000000000000000000003a080000000398f21001c47796c300000000000a8200358ea100000348800ca80000000000190718e21b4200000000c22001a0800c02000005c4000000000000016c4005a100000000582ac5546a0d31a4344400000000002790009c2000000000013440000000128c00491000000000008e51480000088200000431806fc5f08007a2e15b8b6100000000000000000000006a2d0400000644bcd43a173e46d0ba0f81a425040862000000288230220000080000000000000 0x186503089862120c00617e0c304a05f240b34a16c942b1265aa50aa48168542a4a05d92093043669224810d4241b02833a0a64410d313c902611e0c2b1a447011a8483360a63410d3819a64b1480f28d2446020826891604208a65104ca1079144c2249850238880413c1324d1e4ea509b481341324c0f49a5082099309025d184b932924a12294235204083c938b90c172142e4614e8a285104fa1c26c18458b299125020518c104c732a2ca535c0a0a001f2b026de54588a6af9415c262b04854426a60416e282b64c508189f81f390366205ca809ba45c29022a013d2c219f02f28046aa1754c289c02927042b48cd3c27a50434407e7a0bcdc1493023250429c1349008ac1324908246084600891011360524208480091d12e1f2443008878091912e 13 5 11 4 11 8 0
def S_2n := stOf M_5 N_5 32 7 197 8 19 D_2n
def V_2n := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2n : MvOK M_5 G_2n V_2n := dM (by decide +kernel)
def Q_2n (c : Array Bound) : Nat → List Bound := palB c 0x300000060000360000001c0c00006038000000000006db6bb7bc7db7d00d87fb0db0df7b80036db0c06c30c06ca8e00036d861b07b6dc6dbec3ec00d80c62efb6db6e14eb657 0x8ebd58c96330d80c00 0x6214070531329740241806361025764052871045 3 9 3 4
def J_2n := Q_2n C_2n.toArray
def X_2n := dagCheckNodeFastBin M_5 G_2n P_2n J_2n 197 0 S_2n V_2n L_2n
theorem R_2n : RootOK 32 M_5 G_2n J_2n 197 S_2n V_2n L_2n E_2n N_5 7 := ofRR Q_2n
theorem T_2n_0 : Rk 0 128 X_2n := ofRk Q_2n 0 128
theorem T_2n_1 : Rk 128 69 X_2n := ofRk Q_2n 128 69
theorem Y_2n : Rk 0 197 X_2n := (tM 0 128 69 X_2n T_2n_0 T_2n_1)
theorem K_2n : KnownBin C_2n := (eK H_2o (eK H_2p (eK H_2q (eK H_2r (eK H_2s (eK H_2t (eK H_2u (eK H_v (eK H_2v (eK H_f nilK))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2n : Bnd F_2n := mkDagLower P_2n J_2n 0 A_2n K_2n Y_2n R_2n nbMem
def G_2w : Word := 0xfac0
def F_2w : Bound := (M_4,W_4,4,G_2w)
def E_2w := unpackWitnesses W_4 [4616,265220,527362,791041]
def C_2w : List Bound := []
def P_2w := unpP 4 58 0x8f4f2f5e3ead0d1c1f0b0e493d292ca75b078616af8d4d5c5f8b8e2b3f4ea92eac091d1b470c3927591756a606365dae4c8c3b3757ab19264689
def D_2w : Nat := 0x1e
def L_2w := extLB 1 5 D_2w 0x1 0x0 0x0 1 1 0 0 1 1 0
def S_2w := stOf M_4 N_4 16 3 1 1 5 D_2w
def V_2w := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2w : MvOK M_4 G_2w V_2w := dM (by decide +kernel)
def Q_2w (c : Array Bound) : Nat → List Bound := palB c 0x0 0x0 0x0 1 2 1 1
def J_2w := Q_2w C_2w.toArray
def X_2w := dagCheckNodeFastBin M_4 G_2w P_2w J_2w 1 0 S_2w V_2w L_2w
theorem R_2w : RootOK 16 M_4 G_2w J_2w 1 S_2w V_2w L_2w E_2w N_4 3 := ofRR Q_2w
theorem Y_2w : Rk 0 1 X_2w := ofRk Q_2w 0 1
theorem K_2w : KnownBin C_2w := nilK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2w : Bnd F_2w := mkDagLower P_2w J_2w 0 A_2w K_2w Y_2w R_2w nbMem
def G_2x : Word := 0xffd4
def F_2x : Bound := (M_4,W_4,5,G_2x)
def E_2x := unpackWitnesses W_4 [1027,263168,526336,790528]
def C_2x : List Bound := [F_g]
def P_2x := unpP 4 44 0x5e3e0d1c0b1a58381f070e163d345b525c3a5f091b183f0a561d39360c17145906125d3b1937575408040232
def D_2x : Nat := 0x0
def L_2x := extLB 1 2 D_2x 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_2x := stOf M_4 N_4 16 4 0 1 2 D_2x
def V_2x := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2x : MvOK M_4 G_2x V_2x := dM (by decide +kernel)
def Q_2x (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_2x := Q_2x C_2x.toArray
def X_2x := dagCheckNodeFastBin M_4 G_2x P_2x J_2x 0 0 S_2x V_2x L_2x
theorem R_2x : RootOK 16 M_4 G_2x J_2x 0 S_2x V_2x L_2x E_2x N_4 4 := ofRR Q_2x
theorem Y_2x : Rk 0 0 X_2x := rfl
theorem K_2x : KnownBin C_2x := (eK H_g nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2x : Bnd F_2x := mkDagLower P_2x J_2x 0 A_2x K_2x Y_2x R_2x nbMem
def G_2y : Word := 0xfffffffefffefec0
def F_2z := sF 0x5555555555555555 G_2y [1,2,3,4,5] 10
theorem H_2z : Bnd F_2z := dSB [s01,s12,s23,s34,s45] H_1h
def F_2y : Bound := (M_6,W_6,11,G_2y)
def E_2y := unpackWitnesses W_6 [4616,265220,527362,791041,1057281,1327617]
def C_2y : List Bound := [F_2z]
def P_2y := unpP 6 60 0xca13411c0cf04b0090f30db08e00a1070b209a04d0c908707105900c0471460300181490060c643083082822821841816515514d82482212411410c4144120e30d30cb20c20a8210a209208a0c7147411061051049086106209
def D_2y : Nat := 0x0
def L_2y := extLB 1 2 D_2y 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_2y := stOf M_6 N_6 64 10 0 1 2 D_2y
def V_2y := dagMoves ([] : List (DagMoveRecord 256))
theorem A_2y : MvOK M_6 G_2y V_2y := dM (by decide +kernel)
def Q_2y (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_2y := Q_2y C_2y.toArray
def X_2y := dagCheckNodeFastBin M_6 G_2y P_2y J_2y 0 0 S_2y V_2y L_2y
theorem R_2y : RootOK 64 M_6 G_2y J_2y 0 S_2y V_2y L_2y E_2y N_6 10 := ofRR Q_2y
theorem Y_2y : Rk 0 0 X_2y := rfl
theorem K_2y : KnownBin C_2y := (eK H_2z nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_2y : Bnd F_2y := mkDagLower P_2y J_2y 0 A_2y K_2y Y_2y R_2y nbMem
def G_30 : Word := 0xfec0
def F_30 : Bound := (M_4,W_4,5,G_30)
def E_30 := unpackWitnesses W_4 [4616,265220,527362,791041]
def C_30 : List Bound := [F_2]
def P_30 := unpP 4 56 0x8f4f2f5e3e0d1f1c0e0b3d1a2c495b294a0786168d4d5c5f8b8e2b4e3a3f1b092e0a471d39270c17565906365d4c3b8c8a2a375719264689
def D_30 : Nat := 0x0
def L_30 := extLB 1 2 D_30 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_30 := stOf M_4 N_4 16 4 0 1 2 D_30
def V_30 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_30 : MvOK M_4 G_30 V_30 := dM (by decide +kernel)
def Q_30 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_30 := Q_30 C_30.toArray
def X_30 := dagCheckNodeFastBin M_4 G_30 P_30 J_30 0 0 S_30 V_30 L_30
theorem R_30 : RootOK 16 M_4 G_30 J_30 0 S_30 V_30 L_30 E_30 N_4 4 := ofRR Q_30
theorem Y_30 : Rk 0 0 X_30 := rfl
theorem K_30 : KnownBin C_30 := (eK H_2 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_30 : Bnd F_30 := mkDagLower P_30 J_30 0 A_30 K_30 Y_30 R_30 nbMem
def G_31 : Word := 0xfffffffefffafcc0
def F_31 : Bound := (M_6,W_6,10,G_31)
def E_31 := unpackWitnesses W_6 [8720,265220,527362,791554,1057281,1327617]
def C_31 : List Bound := [F_1p]
def P_31 := unpP 6 60 0x10e0ca0b205908e04b10707101804d00a08703025100c0471464a248a4860060c64b243026983082882422825949a49616521841841482212415514d24d24b0e311410c20c20a8210a20d30cb0c714749306105108a086106411
def D_31 : Nat := 0x0
def L_31 := extLB 1 2 D_31 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_31 := stOf M_6 N_6 64 9 0 1 2 D_31
def V_31 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_31 : MvOK M_6 G_31 V_31 := dM (by decide +kernel)
def Q_31 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_31 := Q_31 C_31.toArray
def X_31 := dagCheckNodeFastBin M_6 G_31 P_31 J_31 0 0 S_31 V_31 L_31
theorem R_31 : RootOK 64 M_6 G_31 J_31 0 S_31 V_31 L_31 E_31 N_6 9 := ofRR Q_31
theorem Y_31 : Rk 0 0 X_31 := rfl
theorem K_31 : KnownBin C_31 := (eK H_1p nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_31 : Bnd F_31 := mkDagLower P_31 J_31 0 A_31 K_31 Y_31 R_31 nbMem
def G_32 : Word := 0xfd50
def F_33 := sF 0x3333 G_32 [0,2,3] 4
theorem H_33 : Bnd F_33 := dSB [s12,s23] H_g
def F_32 : Bound := (M_4,W_4,5,G_32)
def E_32 := unpackWitnesses W_4 [2053,267785,526336,790528]
def C_32 : List Bound := [F_33]
def P_32 := unpP 4 56 0x2f9e5e3e0d7c1c0b7a1a1f580e383d162c945b347e9c5c9f2b5f9a7d3a3f1b182e0a561d28360c06747b24147f5d3b9d982a267608049b54
def D_32 : Nat := 0x0
def L_32 := extLB 1 2 D_32 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_32 := stOf M_4 N_4 16 4 0 1 2 D_32
def V_32 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_32 : MvOK M_4 G_32 V_32 := dM (by decide +kernel)
def Q_32 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_32 := Q_32 C_32.toArray
def X_32 := dagCheckNodeFastBin M_4 G_32 P_32 J_32 0 0 S_32 V_32 L_32
theorem R_32 : RootOK 16 M_4 G_32 J_32 0 S_32 V_32 L_32 E_32 N_4 4 := ofRR Q_32
theorem Y_32 : Rk 0 0 X_32 := rfl
theorem K_32 : KnownBin C_32 := (eK H_33 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_32 : Bnd F_32 := mkDagLower P_32 J_32 0 A_32 K_32 Y_32 R_32 nbMem
def G_34 : Word := 0xfffffffefffefd54
def F_35 := sF 0x3333333333333333 G_34 [0,2,3,4,5] 9
theorem H_35 : Bnd F_35 := dSB [s12,s23,s34,s45] H_o
def F_34 : Bound := (M_6,W_6,10,G_34)
def E_34 := unpackWitnesses W_6 [1027,263168,526336,790528,1057281,1327617]
def C_34 : List Bound := [F_35]
def P_34 := unpP 6 60 0xcf1cd1461f705904d04b0c617501800c00a1c40f32511cb0060440718088048021c20304084044020424308308288212692594184111e71d71cf82482224816515514d4144121c60e30d30cb24d24b1440610510080040020c2
def D_34 : Nat := 0x0
def L_34 := extLB 1 2 D_34 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_34 := stOf M_6 N_6 64 9 0 1 2 D_34
def V_34 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_34 : MvOK M_6 G_34 V_34 := dM (by decide +kernel)
def Q_34 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_34 := Q_34 C_34.toArray
def X_34 := dagCheckNodeFastBin M_6 G_34 P_34 J_34 0 0 S_34 V_34 L_34
theorem R_34 : RootOK 64 M_6 G_34 J_34 0 S_34 V_34 L_34 E_34 N_6 9 := ofRR Q_34
theorem Y_34 : Rk 0 0 X_34 := rfl
theorem K_34 : KnownBin C_34 := (eK H_35 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_34 : Bnd F_34 := mkDagLower P_34 J_34 0 A_34 K_34 Y_34 R_34 nbMem
def G_36 : Word := 0xfffffffffffffefefffffffcfefafc00
def F_37 := sF 0xaaaa0000aaaa G_36 [1,2,3,5] 5
theorem H_37 : Bnd F_37 := dSB [f0,s01,s12,s23,s35,s45] H_1
def F_38 := sF 0x50500000505 G_36 [1,3,5] 4
theorem H_38 : Bnd F_38 := dSB [s01,s13,s25,s45] H_0
def F_39 := sF 0xf000f00000000000f000f00 G_36 [0,1,4,6] 5
theorem H_39 : Bnd F_39 := dSB [f3,s14,s26,s34,s46,s56] H_3
def F_3a := sF 0x330033000000000033003300 G_36 [0,2,4,6] 5
theorem H_3a : Bnd F_3a := dSB [f3,s14,s26,s36,s56] H_3
def F_3b := sF 0x330033003300330033003300330033 G_36 [0,2,4,5,6] 8
theorem H_3b : Bnd F_3b := dSB [s12,s25,s34,s46] H_7
def F_3c := sF 0xf0f00000f0f00000f0f00000f0f G_36 [0,1,3,5,6] 7
theorem H_3c : Bnd F_3c := dSB [s13,s23,s35,s46] H_9
def F_3d := sF 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f G_36 [0,1,3,4,5,6] 10
theorem H_3d : Bnd F_3d := dSB [s13,s23,s34,s45,s56] H_13
def F_3e := sF 0x3333000033330000333300003333 G_36 [0,2,3,5,6] 7
theorem H_3e : Bnd F_3e := dSB [s13,s35,s46] H_9
def F_3f := sF 0x550055005500550055005500550055 G_36 [1,2,4,5,6] 8
theorem H_3f : Bnd F_3f := dSB [s01,s12,s24,s35,s46,s56] H_7
def F_3g := sF 0xf0f0f0f0000 G_36 [0,1,3,4] 6
theorem H_3g : Bnd F_3g := dSB [f5,s04,s23,s34] H_i
def F_3h := sF 0x33333333333333333333333333333333 G_36 [0,2,3,4,5,6] 10
theorem H_3h : Bnd F_3h := dSB [s13,s35,s56] H_1o
def F_3i := sF 0x5000000050000000500000005 G_36 [1,5,6] 4
theorem H_3i : Bnd F_3i := dSB [s01,s15,s26,s35,s46] H_0
def F_3j := sF 0x2222000022220000222200002222 G_36 [2,3,5,6] 5
theorem H_3j : Bnd F_3j := dSB [f0,s02,s13,s25,s36,s45,s56] H_3
def F_3k := sF 0x1100110000000000110011 G_36 [2,4,6] 4
theorem H_3k : Bnd F_3k := dSB [s02,s14,s26,s36,s56] H_0
def F_3l := sF 0xffffffff00000000ffffffff G_36 [0,1,2,3,4,6] 9
theorem H_3l : Bnd F_3l := dSB [s56] H_1q
def F_3m := sF 0x55555555555555555555555555555555 G_36 [1,2,3,4,5,6] 10
theorem H_3m : Bnd F_3m := dSB [s04,s13,s23,s36,s46] H_27
def F_3n := sF 0x333333330000000033333333 G_36 [0,2,3,4,6] 7
theorem H_3n : Bnd F_3n := dSB [s03,s13,s24,s36,s56] H_9
def F_3o := sF 0xf0f0f0f000000000f0f0f0f G_36 [0,1,3,4,6] 7
theorem H_3o : Bnd F_3o := dSB [s03,s13,s24,s46,s56] H_b
def F_3p := sF 0x2222222222222222 G_36 [2,3,4,5] 5
theorem H_3p : Bnd F_3p := dSB [f0,s02,s13,s25,s34,s45] H_3
def F_3q := sF 0x300030000000000030003 G_36 [0,4,6] 4
theorem H_3q : Bnd F_3q := dSB [s14,s26,s34,s46,s56] H_0
def F_3r := sF 0xa0a0a0a0a0a0a0a G_36 [1,3,4,5] 5
theorem H_3r : Bnd F_3r := dSB [f0,s01,s13,s25,s34] H_3
def F_3s := sF 0xf0f0000000000000f0f00 G_36 [0,1,3,6] 6
theorem H_3s : Bnd F_3s := dSB [f4,s03,s13,s26,s46,s56] H_i
def F_3t := sF 0xcccc3333cccc3333 G_36 [0,1,2,3,5] 8
theorem H_3t : Bnd F_3t := dSB [f4,s12,s23,s35,s45] H_2k
def F_3u := sF 0x33cc33cc0000000033cc33cc G_36 [0,1,2,4,6] 8
theorem H_3u : Bnd F_3u := dSB [f3,s01,s34,s46,s56] H_2n
def F_3v := sF 0xaa55aa5500000000aa55aa55 G_36 [0,1,2,4,6] 8
theorem H_3v : Bnd F_3v := dSB [f3,s01,s12,s24,s34,s46,s56] H_7
def F_3w := sF 0x55555555 G_36 [1,2,3,4] 4
theorem H_3w : Bnd F_3w := dSB [s01,s14] H_2w
def F_3x := sF 0x555555550000 G_36 [1,2,3,4] 5
theorem H_3x : Bnd F_3x := dSB [f5,s04,s23] H_2x
def F_3y := sF 0xf0f0000000000000f0f G_36 [0,1,3,6] 4
theorem H_3y : Bnd F_3y := dSB [s13,s23,s36,s46,s56] H_2w
def F_3z := sF 0x33333333 G_36 [0,2,3,4] 4
theorem H_3z : Bnd F_3z := dSB [s13,s34] H_2w
def F_40 := sF 0xaa55aa55aa55aa55aa55aa55aa55aa55 G_36 [0,1,2,4,5,6] 11
theorem H_40 : Bnd F_40 := dSB [f3,s01,s12,s24,s34,s45,s56] H_2y
def F_41 := sF 0xaaaaaaaa55555555 G_36 [0,1,2,3,4] 7
theorem H_41 : Bnd F_41 := dSB [f5,s01,s14] H_l
def F_42 := sF 0xaa00aa00550055 G_36 [0,1,2,4] 5
theorem H_42 : Bnd F_42 := dSB [f5,s01,s12,s24,s34] H_30
def F_43 := sF 0xcccc3333cccc3333cccc3333cccc3333 G_36 [0,1,2,3,5,6] 10
theorem H_43 : Bnd F_43 := dSB [f4,s13,s35,s46] H_31
def F_44 := sF 0x5500aa005500aa G_36 [0,1,2,5] 5
theorem H_44 : Bnd F_44 := dSB [f4,s35,s45] H_32
def F_45 := sF 0x55aa55aa55aa55aa55aa55aa55aa55aa G_36 [0,1,2,4,5,6] 10
theorem H_45 : Bnd F_45 := dSB [f3,s35,s56] H_34
def F_36 : Bound := (M_7,W_7,12,G_36)
def E_36 := unpackWitnesses W_7 [8720,267272,530440,791554,1057281,1328130,1606145]
def C_36 : List Bound := [F_37,F_38,F_29,F_39,F_3a,F_3b,F_3c,F_3d,F_3e,F_3f,F_3g,F_3h,F_3i,F_3j,F_3k,F_3l,F_1z,F_15,F_3m,F_3n,F_3o,F_3p,F_3q,F_3r,F_3s,F_3t,F_3u,F_3v,F_3w,F_3x,F_3y,F_3z,F_40,F_41,F_42,F_43,F_44,F_45]
def P_36 := unpP 7 60 0x2548932814085020c10b142a644c13244a940c102881103c710a049924690a591283460e9c3970e3d02481082c50c983160c38c1c428e44909102a50a5428d245902281041c3089021408308143068c1905081a3064c18b123448b244c0c10488091042840c1028811
def D_36 : Nat := 0x4992c2b9226e1114610b4e1038a0f66e0f16a0f1072d86a0d6060d62a0bc058b949ab5254b5050b4272b28f2b029cb0686af29eaf27eaf8f4ae682ae2f4ae2ecae27cae684ad29cad4f2aa482aa462aa118a9118a50729c2709a2e0952649524e944e092484920729248091082916848d4608b6808a5188a2788a692885008646086700826808250081280815007e4e07d25a7d4e07b2fa7b5007a49e7747a759006d8c06d8e06c8a06c25a6c6e06b6a06b9006a8c06a2606a700686e06747a675006670065284642806409c64084644e0634905a07259278578c05608056278550725205251682500f84d0724c0724a69c49686496844947a4946a495004807247686454e0456e04249c3e7003c2e23b2823b2663b2523b04e396e0374e236486364723605835482340583329c310d83109c31058316e02e4e02c0482a8a22949c29052298a4274bc276e0264f22548625462256d624466242d6242d22426624246246a222682223182207c222e0203181f2a41f0bc1f0981f0581f4901e2901e0921e0901e0881e0721d6861c2541c69c1b6861b6841b4e01a4641a27c1a4c0194641927e1926e1925a19686184e01846418460182fa1828618692175001746417264174721670015684154841509c1507c14500132a4132a01328413280130a4136861249e122e0124a4114a0112bc112a4112981105811900108c0108a0102a4102a010260100a4107000f4a40f4a00f2bc0f2a40f1180f0580f6860e4e00e0f80e07c0e2720d0720d2520c0520c69e0b6860b27e0b2760b26e0b2660b0360b0260b6820a27c0a0320a6840929c090320969c0868608684084e00829e0829c0828408032084c207476074660769a06682064e20648206476064660607c0605c064c205476054660507e050760506e050660505e05046054e204486044620409c0405c04686034e203486034720346603462030fa030f80309c03086030840305c030460369e02686024e0024640228402280022640209e0209c02086020840207e0207c020760206e02066020640247e01466012c2012660125601246010720106601062010560104601026010fe00
def L_36 := extLB 9 20 D_36 0x272100000000000000000000000000000002701000000000000000000000000000000000000000000000000000000009b84000000000000000009b040000000000000000000000009a8400000000000000000000000000000000000000000268100000000000000990800000000000000000000000000000000000000000000000000000000000000000000000000000000000262100025e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c1000000096840000000000958a541000252100024e2920e3e58e8800000023438c8400000000008c0400000000000000000000000000022e100022c1000000000000008a0a26100022038708000000000086840008606123000210100020c200000000002082810800000020217f880007e89f8100000007d840007d040000000000000000000000007c09ea37989e030001de17689d817585ce473040000000000000000000000000001ca172040007185c2270040000001be16f05ba100000006e05b610001b416a95a81698400068880000001a01000000000019e100019c16510000648400064058a3620586161040005f1000000017a1000178100017615c0c0005b096a1590d586000150400014e151153a54e053424b8d283479512642910814010fe13c98ec33818d27311cbc42e08b4229209e3260c888208c72818245650f341b100b0001 0x234200000000000000000000000000000000000000000000000000000008c8800000000000000000000008c0800000000000000022e3161000000000000000045440011410000000000000000000000000000000000000008988002243111880c3c40000000000000000000000000000000000000021c2000868c30400000085880000010a184880000000000000000000000000000000000000042040010710004184001051820800000103100000000000000000000000000810c009fe2fd27e08001f62fa17c13d4de46f110000000000f017713b09d6200075080000000000000001d220000000001d020000000001ce2000721b8c4000e036f88000000db46d0b5cc000d346890001a02ce26688000000c94640b18800000061200000000000000000000c1100000000000000000000000bd45ca00000000005c0800166ab21588ac055e200000000000000000002b0d50800052228c54069f100027840009d100026c9324981000000000096248aa3c90f000043080010a284100000010628213f99f480007b23d08000ee60003a91cc80007210001c440006f200000000000003529990c66000301974cb4659100015c80000000001584a0c47920b0f5072834519100005c800016880000002c100000005081ea0bb84941c806800000cc0420000010000000000 0x1394a26c984dc399b265369f26a264d5409a25b3310a64214cd409928131d0261204be3096a65164c263b8454208a0411350224984453087a61222325a9c47c8c953190d4c23c464748c8e0a51b142189846842942f3235064298c9979912831e4c642a146d8c85c811a63214914642e84a611813a2d1845f8086a81154fa021fbbc338a27d124fe001fbb83388a7eff0fdf41dbd437768670d9020e27c14437f07b0c5b61699c183f820670a509fa1ec228083a64ec0ca0c98416427e29ceb50a062741240782890213202a9401507f280fc149f6c03e5527baa0f4501e4293e1527b2a0f3501e2293c04277ca4ee941d8af3ad5273058ea231d23e3a08c73918e59c14210a78116dc62c4501409127822724e2df905b518b09406cc60d8909af2026c216b480d58c134982e8436e832cf1057219af9406cce099085b1402dc414c042d2064c208b5e704b842d453da024b384364082bd0e56a18b441930022b608d44993434262290c24e19da1259306689cbe4a19827255306589c9404991a124d306389e924c18c27a452260844904891e982f7405e078ba9456f20a392258118610896ba02353030060a70b16646ab48c558a28c4c144942b08c45a60b21f55421a292254884a60894eb0a263252a64998c13740262424bc808e508f027184424b284935011a9921c4f418867e0fcec1f1a033300649550924a02313245a608613d04219f43f3a8766c0dcce199f03f3a0766b0dccc19a144f408867b0fcf41e9a83539874650c8f2a71c94a34a8c64508e2241784c2cae24b4848020874132c2e2515049c9c9293324a62454847e208a833100421c04c911910c491f086381045e1d8a4330d842454c87a208b83b140661304484248f0431b882270c482248ec431b0822d0e44c19894310d0420d04432910803209844184882e9103422 14 5 13 4 10 9 0
def S_36 := stOf M_7 N_7 128 11 314 9 20 D_36
def V_36 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_36 : MvOK M_7 G_36 V_36 := dM (by decide +kernel)
def Q_36 (c : Array Bound) : Nat → List Bound := palB c 0xaf5e8509f56bd7af5ead5ae00057af5e7800154029ad52a80ad3e756911ea56a95aa3283529c7ad5a3239b5a72aac5eb53a74eb4c8e7204e9d4e9d39a666d68d4e180a4ae5cc85366d299326328b31dcc454a0c48d225cb3c9e5cb972e40c96e25d2954a51a3f2a4d195268c992dd03293154c564a4d8d22fc8be6488cd18ae68c5a3162d15d2223a18dd1c950164c4a2f0b0d4ec97aa4c62aae1e8e03768993168a9a4376c3930daa8e28d7a721a506c603f749283e66914246ab4ea5a0c1f3d78d4ab378f03ac434281946c1f1484f9d2242a563146ed73974b9b20724d531707db386ed9ad06ad19826878939654089d32718b05e6d71a20f570f5a3808d0830cac1628498101c3ab3018bab 0xae16b08aa22a08a622908a2228089e227089a22608962250892224088e223088a22208862210882220087e21f087a21e087621d087221c086e21b086a21a08662190862218085e217085a21608562150852214084e213084a21208462110842210083e20f083a20e083620d083220c082e20b082a20a08262090822208081e207081a20608162050812204080e2030809e41e905280aa0028000 0x27453c06c370a3c08897183811407493d10c404a3002910da09900568234a38110c34910100a0d124128430674e19d39a08a10144315c5407c128990344600e14941628010c10b15800a0d110044358938134c28901c0d161a31f7005ce45e7030227c138268a7091437c01013ca08c25e64a70010128404090b3d724429e74521724a0236c674e8916980990ce31b3c324b00a30668a24300505f3890053433120cb84738068440e24014330e44024a1430094453c210128101240b44328e14320f1806913833d014c3571433d220a0443ca00308c3571432cf1c02823c54072c17c570065310110a71030014344c6c940b1c07070102454437c168040914358a8d03c914629e40f2c548779114300b1dc25d1503c72c10d03c92c40070100c52d208a10a1432c01dc0590112850ce79c0cf24b00a41a38a0050833832c014f08a28940f1c501629024f1cb0c02a545048408358300f24828102544c2450837d23c50022811d03c500b08a11014f1d22c304300b24f08a0cf21240508600615048f2c74450032ca1dc8d025b14700e4806cb24734a44500f2d210a1850cb48f08a28944c3c01414031521cb3c16913804091430c014f48a1df70300f14a0817031403d22ca3c640324730581b2502cf14718e0d03c91c54061473cb48a4463c34091c518f1501d22c14503c500b1022890c02995057c161124064a1437c128638300f4051c97032900091cb3c1 7 14 4 6
def J_36 := Q_36 C_36.toArray
def X_36 := dagCheckNodeFastBin M_7 G_36 P_36 J_36 314 0 S_36 V_36 L_36
theorem R_36 : RootOK 128 M_7 G_36 J_36 314 S_36 V_36 L_36 E_36 N_7 11 := ofRR Q_36
theorem T_36_0 : Rk 0 128 X_36 := ofRk Q_36 0 128
theorem T_36_1 : Rk 128 128 X_36 := ofRk Q_36 128 128
theorem T_36_2 : Rk 256 58 X_36 := ofRk Q_36 256 58
theorem Y_36 : Rk 0 314 X_36 := (tM 0 256 58 X_36 (tM 0 128 128 X_36 T_36_0 T_36_1) T_36_2)
set_option maxRecDepth 100000 in
theorem K_36 : KnownBin C_36 := (eK H_37 (eK H_38 (eK H_29 (eK H_39 (eK H_3a (eK H_3b (eK H_3c (eK H_3d (eK H_3e (eK H_3f (eK H_3g (eK H_3h (eK H_3i (eK H_3j (eK H_3k (eK H_3l (eK H_1z (eK H_15 (eK H_3m (eK H_3n (eK H_3o (eK H_3p (eK H_3q (eK H_3r (eK H_3s (eK H_3t (eK H_3u (eK H_3v (eK H_3w (eK H_3x (eK H_3y (eK H_3z (eK H_40 (eK H_41 (eK H_42 (eK H_43 (eK H_44 (eK H_45 nilK))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_36 : Bnd F_36 := mkDagLower P_36 J_36 0 A_36 K_36 Y_36 R_36 nbMem
def G_46 : Word := 0xfffffffffffffffffffffffefffffffefffffffefffffffaffffeeeeeeee0000
def F_47 := sF ((r6 0xf0f0f0f0f0f0f0f)) G_46 [0,1,3,4,5,6,7] 12
theorem H_47 : Bnd F_47 := dSB [s03,s23,s35,s46,s56,s67] H_36
def F_46 : Bound := (M_8,W_8,13,G_46)
def E_46 := unpackWitnesses W_8 [8720,271376,559168,823360,1057281,1327617,1606145,1901057]
def C_46 : List Bound := [F_47]
def P_46 := unpP 8 60 0x60624041088809490a2a0a1a2c2e2c2d0787084809290919282a28290686074707270717242624250585064606260616a0a8a0a4202220210484054505250515808880841c1e1c1d038304440323031360686064181a18190282034302220212424a42461416141501810141012101114048404410121011
def D_46 : Nat := 0x0
def L_46 := extLB 1 2 D_46 0x0 0x0 0x0 0 0 0 0 1 1 0
def S_46 := stOf M_8 N_8 256 12 0 1 2 D_46
def V_46 := dagMoves ([] : List (DagMoveRecord 256))
theorem A_46 : MvOK M_8 G_46 V_46 := dM (by decide +kernel)
def Q_46 (c : Array Bound) : Nat → List Bound := palB c 0x1 0x4 0x0 1 2 1 1
def J_46 := Q_46 C_46.toArray
def X_46 := dagCheckNodeFastBin M_8 G_46 P_46 J_46 0 0 S_46 V_46 L_46
theorem R_46 : RootOK 256 M_8 G_46 J_46 0 S_46 V_46 L_46 E_46 N_8 12 := ofRR Q_46
theorem Y_46 : Rk 0 0 X_46 := rfl
theorem K_46 : KnownBin C_46 := (eK H_47 nilK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem H_46 : Bnd F_46 := mkDagLower P_46 J_46 0 A_46 K_46 Y_46 R_46 nbMem
theorem binLowerEq {m m2 : Word} {s s2 : List Word} {t t2 : Word} {k : Nat}
    (hm : m = m2) (hs : s = s2) (ht : t = t2) (h : BinLower m s t k) : BinLower m2 s2 t2 k := by
  subst hm; subst hs; subst ht; exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootLower : BinLower (fullMask 256) qBase qGoal 13 :=
  binLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) H_46

end PEqualNP.Outside.L_meta_121184.Cert

namespace PEqualNP.Outside.L_meta_121184
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_121184.Contraction

def upperGates : List Gate := [⟨.or, [6, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [19, 18]⟩]
def graphList : List Nat := [0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7]
def edgeValue (s : List Bool) : Bool := decide (∃ i < graphList.length / 2,
  s.getD (graphList.getD (2*i) 0) false = true ∧ s.getD (graphList.getD (2*i+1) 0) false = true)
theorem upper_shape : ∀ g ∈ upperGates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [upperGates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩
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
  | 0, s => Circuit.eval ⟨upperGates, 20⟩ s == edgeBool s
  | k + 1, s => checkUpper k (false :: s) && checkUpper k (true :: s)
set_option maxHeartbeats 0 in
theorem checkUpper_ok : checkUpper 8 [] = true := by decide +kernel
theorem checkUpper_at : ∀ (k : Nat) (s : List Bool), checkUpper k s = true →
    ∀ (t : List Bool), t.length = k → Circuit.eval ⟨upperGates, 20⟩ (t.reverse ++ s) = edgeBool (t.reverse ++ s)
  | 0, s, h, [], _ => beq_iff_eq.mp h
  | k + 1, s, h, b :: t, hl => by
    simp only [checkUpper, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.reverse_cons, List.append_assoc]
    cases b
    · exact checkUpper_at k (false :: s) h.1 t hl
    · exact checkUpper_at k (true :: s) h.2 t hl
theorem upper_sem (x : Fin 8 → Bool) :
    Circuit.eval ⟨upperGates, 20⟩ (List.ofFn x) = edgeValue (List.ofFn x) := by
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
theorem countBinary (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 13)
    (gates : List Gate) (o : Nat) (hfan : FanInTwo ⟨gates, o⟩)
    (he : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = edgeValue (List.ofFn x)) :
    13 ≤ countNonNot gates := by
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

theorem finish (lb : BinLower (fullMask 256) Cert.qBase Cert.qGoal 13)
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
    refine ⟨upperGates,20,upper_shape,?_,upper_sem⟩
    change 13 ≤ gates.length
    omega
  · refine ⟨gates,o,?_,Nat.le_refl _,he⟩
    intro g h
    obtain ⟨hop, len⟩ := hg g h
    refine ⟨?_,len⟩
    rcases hop with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (hn ⟨g,h,h₃⟩).elim

end PEqualNP.Outside.L_meta_121184

theorem PEqualNP.Outside.L_meta_121184 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hu
  apply PEqualNP.Outside.L_meta_121184.finish _ gates o hg hu
  exact PEqualNP.Outside.L_meta_121184.Cert.rootLower
