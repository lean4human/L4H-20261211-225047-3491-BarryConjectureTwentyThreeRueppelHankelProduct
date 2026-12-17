import Target
import Mathlib

/-!
Barry's Conjecture 23 on the Rueppel Hankel product (OEIS A268411).

Proof outline:
1. The Rueppel sequence r(k) = [k + 1 is a power of 2] satisfies r(0) = 1,
   r(2t + 1) = r(t), and r(2t + 2) = 0.
2. Splitting rows and columns of the m x m Hankel matrices M_h(m) and M_H(m)
   into even and odd indices gives exact block recurrences:
   - H(2k) = h(k) * H(k), H(2k + 1) = h(k + 1) * H(k)
   - h(2k) = (-1)^k * h(k)^2, h(2k + 1) = (-1)^k * H(k)^2.
3. Strong induction gives h(m) = (-1)^(m / 2) and H(m)^2 = 1 for all m.
4. For P(m) = (-1)^(m - 1) * h(m) * H(m) and runCount(m) the number of runs
   of ones in the binary expansion of m, both P(m) and -(-1)^(runCount m)
   satisfy the same binary recurrence on m -> m / 2, yielding
   1 + (-1)^n * h(n + 1) * H(n + 1) = 2 * (runCount (n + 1) % 2).
-/

private def rueppelFn (k : ℕ) : ℤ :=
  if k + 1 = 2 ^ Nat.log2 (k + 1) then 1 else 0

private def mhMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val)

private def mHMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val + 1)

private def hdet (m : ℕ) : ℤ := (mhMat m).det

private def Hdet (m : ℕ) : ℤ := (mHMat m).det

private def runCount (m : ℕ) : ℕ :=
  Finset.sum (Finset.range m) fun j =>
    if (m / 2 ^ j) % 2 = 1 ∧ (m / 2 ^ (j + 1)) % 2 = 0 then 1 else 0

private lemma rueppelFn_zero : rueppelFn 0 = 1 := by
  decide

private lemma log2_two_mul {a : ℕ} (ha : a ≠ 0) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ha
  have h2 := Nat.lt_log2_self (n := a)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

private lemma rueppelFn_two_mul_add_one (t : ℕ) : rueppelFn (2 * t + 1) = rueppelFn t := by
  unfold rueppelFn
  have h1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  rw [h1, log2_two_mul (by omega), pow_succ']
  have hiff : 2 * (t + 1) = 2 * 2 ^ Nat.log2 (t + 1) ↔ t + 1 = 2 ^ Nat.log2 (t + 1) := by omega
  simp [hiff]

private lemma rueppelFn_two_mul_add_two (t : ℕ) : rueppelFn (2 * t + 2) = 0 := by
  unfold rueppelFn
  have hne : 2 * t + 2 + 1 ≠ 2 ^ Nat.log2 (2 * t + 2 + 1) := by
    intro heq
    have hge : 1 ≤ Nat.log2 (2 * t + 2 + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    have heven : 2 ∣ 2 ^ Nat.log2 (2 * t + 2 + 1) := dvd_pow_self 2 (by omega)
    rw [← heq] at heven
    omega
  simp [hne]

private def swapPrefix (k : ℕ) : ℕ → Equiv.Perm (Fin k ⊕ Fin k)
  | 0 => 1
  | j + 1 =>
    if h : j < k then
      Equiv.swap (Sum.inl ⟨j, h⟩) (Sum.inr ⟨j, h⟩) * swapPrefix k j
    else
      swapPrefix k j

private lemma swapPrefix_apply_inl (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inl i) = if i.val < j then Sum.inr i else Sum.inl i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_apply_inr (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inr i) = if i.val < j then Sum.inl i else Sum.inr i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_eq_sumComm (k : ℕ) :
    swapPrefix k k = Equiv.sumComm (Fin k) (Fin k) := by
  ext x
  cases x with
  | inl i => simp [swapPrefix_apply_inl, i.isLt]
  | inr i => simp [swapPrefix_apply_inr, i.isLt]

private lemma sign_swapPrefix (k j : ℕ) (hj : j ≤ k) :
    ((Equiv.Perm.sign (swapPrefix k j) : ℤ)) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    have hjk : j < k := by omega
    simp only [swapPrefix, hjk, ↓reduceDIte, map_mul, Units.val_mul]
    rw [Equiv.Perm.sign_swap (by simp), ih (by omega)]
    simp [pow_succ']

private lemma sign_sumComm_fin (k : ℕ) :
    ((Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) : ℤ)) = (-1 : ℤ) ^ k := by
  rw [← swapPrefix_eq_sumComm]
  exact sign_swapPrefix k k (le_refl k)

private lemma det_fromBlocks_zero₂₂ {k : ℕ} (E A C : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks E A C 0).det = (-1 : ℤ) ^ k * A.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks E A C 0).submatrix σ id = Matrix.fromBlocks C 0 E A := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks E A C 0)
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks E A C 0).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks E A C 0).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * A.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * A.det * C.det := by ring

private lemma det_fromBlocks_zero₁₁ {k : ℕ} (B C D : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks 0 B C D).det = (-1 : ℤ) ^ k * B.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks 0 B C D).submatrix σ id = Matrix.fromBlocks C D 0 B := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks 0 B C D)
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks 0 B C D).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks 0 B C D).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * B.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * B.det * C.det := by ring

private def evenOddEquiv (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma Hdet_rec (m : ℕ) : Hdet m = hdet ((m + 1) / 2) * Hdet (m / 2) := by
  unfold Hdet hdet
  have hsub :
      (mHMat m).submatrix (evenOddEquiv m) (evenOddEquiv m) =
        Matrix.fromBlocks (mhMat ((m + 1) / 2)) 0 0 (mHMat (m / 2)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, mhMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have h1 : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h1 : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv m) (mHMat m), hsub,
    Matrix.det_fromBlocks_zero₂₁]

private def evenOddEquivEven (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_even (k : ℕ) : hdet (2 * k) = (-1 : ℤ) ^ k * hdet k ^ 2 := by
  unfold hdet
  let E : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => rueppelFn (2 * i.val + 2 * j.val)
  have hsub :
      (mhMat (2 * k)).submatrix (evenOddEquivEven k) (evenOddEquivEven k) =
        Matrix.fromBlocks E (mhMat k) (mhMat k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [Matrix.submatrix_apply, mhMat, evenOddEquivEven, E]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven k) (mhMat (2 * k)), hsub,
    det_fromBlocks_zero₂₂]
  ring

private def oddSplitEquiv (k : ℕ) : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨2 * (i.val + 1), by omega⟩
    | Sum.inr (Sum.inr j) => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then
      Sum.inl ()
    else if h2 : x.val % 2 = 0 then
      Sum.inr (Sum.inl ⟨x.val / 2 - 1, by omega⟩)
    else
      Sum.inr (Sum.inr ⟨x.val / 2, by omega⟩)
  left_inv x := by
    cases x with
    | inl u =>
      cases u
      simp
    | inr y =>
      cases y with
      | inl i =>
        simp only [show ¬(2 * (i.val + 1) = 0) by omega,
          show (2 * (i.val + 1)) % 2 = 0 by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
      | inr j =>
        simp only [show ¬(2 * j.val + 1 = 0) by omega,
          show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
  right_inv x := by
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]; ext; dsimp; omega
    · by_cases h2 : x.val % 2 = 0
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_odd (k : ℕ) : hdet (2 * k + 1) = (-1 : ℤ) ^ k * Hdet k ^ 2 := by
  unfold hdet Hdet
  let v : Matrix (Fin k ⊕ Fin k) Unit ℤ :=
    Matrix.of fun x _ =>
      match x with
      | Sum.inl _ => 0
      | Sum.inr i => rueppelFn i.val
  let vT : Matrix Unit (Fin k ⊕ Fin k) ℤ :=
    Matrix.of fun _ y =>
      match y with
      | Sum.inl _ => 0
      | Sum.inr j => rueppelFn j.val
  let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ :=
    Matrix.fromBlocks 0 (mHMat k) (mHMat k) 0
  have hsub :
      (mhMat (2 * k + 1)).submatrix (oddSplitEquiv k) (oddSplitEquiv k) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl u' =>
        cases u'
        simp [Matrix.submatrix_apply, mhMat, oddSplitEquiv, rueppelFn_zero]
      | inr y' =>
        cases y' with
        | inl j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + 2 * (j.val + 1) = 2 * j.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + (2 * j.val + 1) = 2 * j.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
    | inr x' =>
      cases x' with
      | inl i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * (i.val + 1) + 0 = 2 * i.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₁,
              Matrix.zero_apply]
            have h1 : 2 * (i.val + 1) + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₂]
            have h1 : 2 * (i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
      | inr i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * i.val + 1 + 0 = 2 * i.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₁]
            have h1 : 2 * i.val + 1 + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply]
            have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
  let L : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℤ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 (-v) (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ)
  have hLdet : L.det = 1 := by
    simp [L]
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => -(rueppelFn i.val * rueppelFn j.val)
  have hmul :
      L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT 0 (Matrix.fromBlocks 0 (mHMat k) (mHMat k) D) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul,
      add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply, v, vT, N, D]
  have hdet_eq :
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det =
        (L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det := by
    rw [Matrix.det_mul, hLdet, one_mul]
  rw [← Matrix.det_submatrix_equiv_self (oddSplitEquiv k) (mhMat (2 * k + 1)), hsub, hdet_eq,
    hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_fromBlocks_zero₁₁]
  ring

private lemma hdet_and_Hdet_sq (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) ∧ Hdet m ^ 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [hdet, Hdet, mhMat, mHMat]
    · by_cases hmod : m % 2 = 0
      · set k := m / 2
        have hmk : m = 2 * k := by omega
        have hklt : k < m := by omega
        have ⟨hhk, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k : hdet (2 * k) = (-1 : ℤ) ^ k := by
          rw [hdet_even, hhk]
          have hsq : ((-1 : ℤ) ^ (k / 2)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsq, mul_one]
        have hH2k : Hdet (2 * k) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1) / 2 = k := by omega
          have h2 : (2 * k) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk, hHk, mul_one]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact ⟨by simpa [show (2 * k) / 2 = k by omega] using hh2k, hH2k⟩
      · set k := m / 2
        have hmk : m = 2 * k + 1 := by omega
        have hklt : k < m := by omega
        have ⟨_, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k1 : hdet (2 * k + 1) = (-1 : ℤ) ^ k := by
          rw [hdet_odd, hHk, mul_one]
        have hhk1_sq : hdet (k + 1) ^ 2 = 1 := by
          by_cases hk0 : k = 0
          · rw [hk0] at hh2k1 ⊢
            norm_num at hh2k1 ⊢
            rw [hh2k1]
            norm_num
          · have hk1lt : k + 1 < 2 * k + 1 := by omega
            have ⟨hhk1, _⟩ := ih (k + 1) (by omega)
            rw [hhk1, ← pow_mul, mul_comm, pow_mul]; norm_num
        have hH2k1 : Hdet (2 * k + 1) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk1_sq, hHk, mul_one]
        exact ⟨by simpa [show (2 * k + 1) / 2 = k by omega] using hh2k1, hH2k1⟩

private lemma hdet_formula (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) :=
  (hdet_and_Hdet_sq m).1

private lemma runCount_eq_sum_ge (m N : ℕ) (hN : m ≤ N) :
    (Finset.sum (Finset.range N) fun j =>
      if (m / 2 ^ j) % 2 = 1 ∧ (m / 2 ^ (j + 1)) % 2 = 0 then 1 else 0) = runCount m := by
  unfold runCount
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hjm
  rw [Finset.mem_range] at hjm
  have hge : m ≤ j := by omega
  have hlt : m < 2 ^ j := lt_of_le_of_lt hge Nat.lt_two_pow_self
  have hdiv : m / 2 ^ j = 0 := Nat.div_eq_of_lt hlt
  simp [hdiv]

private lemma runCount_one : runCount 1 = 1 := by
  decide

private lemma runCount_two_mul {k : ℕ} (hk : 1 ≤ k) : runCount (2 * k) = runCount k := by
  conv_lhs => unfold runCount
  rw [show Finset.range (2 * k) = Finset.range ((2 * k - 1) + 1) by congr 1; omega,
    Finset.sum_range_succ']
  have h0 : (if (2 * k / 2 ^ 0) % 2 = 1 ∧ (2 * k / 2 ^ (0 + 1)) % 2 = 0 then 1 else 0) = 0 := by
    simp
  rw [h0, add_zero]
  have hcongr :
      (Finset.sum (Finset.range (2 * k - 1)) fun j =>
        if (2 * k / 2 ^ (j + 1)) % 2 = 1 ∧ (2 * k / 2 ^ (j + 1 + 1)) % 2 = 0 then 1 else 0) =
      (Finset.sum (Finset.range (2 * k - 1)) fun j =>
        if (k / 2 ^ j) % 2 = 1 ∧ (k / 2 ^ (j + 1)) % 2 = 0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 2 * k / 2 ^ (j + 1) = k / 2 ^ j := by
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
    have h2 : 2 * k / 2 ^ (j + 1 + 1) = k / 2 ^ (j + 1) := by
      rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
    rw [h1, h2]
  rw [hcongr]
  exact runCount_eq_sum_ge k (2 * k - 1) (by omega)

private lemma runCount_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    runCount (2 * k + 1) = runCount k + if k % 2 = 0 then 1 else 0 := by
  conv_lhs => unfold runCount
  rw [Finset.sum_range_succ']
  have h0 :
      (if ((2 * k + 1) / 2 ^ 0) % 2 = 1 ∧ ((2 * k + 1) / 2 ^ (0 + 1)) % 2 = 0 then 1 else 0) =
        if k % 2 = 0 then 1 else 0 := by
    have ha : (2 * k + 1) % 2 = 1 := by omega
    have hb : (2 * k + 1) / 2 = k := by omega
    simp [ha, hb]
  rw [h0]
  have hcongr :
      (Finset.sum (Finset.range (2 * k)) fun j =>
        if ((2 * k + 1) / 2 ^ (j + 1)) % 2 = 1 ∧ ((2 * k + 1) / 2 ^ (j + 1 + 1)) % 2 = 0 then 1 else 0) =
      (Finset.sum (Finset.range (2 * k)) fun j =>
        if (k / 2 ^ j) % 2 = 1 ∧ (k / 2 ^ (j + 1)) % 2 = 0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    have h1 : (2 * k + 1) / 2 ^ (j + 1) = k / 2 ^ j := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (2 * k + 1) / 2 = k := by omega
      rw [this]
    have h2 : (2 * k + 1) / 2 ^ (j + 1 + 1) = k / 2 ^ (j + 1) := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have : (2 * k + 1) / 2 = k := by omega
      rw [this]
    rw [h1, h2]
  rw [hcongr, runCount_eq_sum_ge k (2 * k) (by omega)]

private lemma signed_prod_eq (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ℤ) ^ (m - 1) * hdet m * Hdet m = -(-1 : ℤ) ^ runCount m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hh1 : hdet 1 = 1 := by rw [hdet_formula]; norm_num
      have hH1 : Hdet 1 = 1 := by
        rw [Hdet_rec]
        have hh1' : hdet 1 = 1 := hh1
        have hH0 : Hdet 0 = 1 := by simp [Hdet, mHMat]
        simp [hh1', hH0]
      rw [hh1, hH1, runCount_one]
      norm_num
    · by_cases hmod : m % 2 = 0
      · set k := m / 2
        have hmk : m = 2 * k := by omega
        have hk1 : 1 ≤ k := by omega
        have hklt : k < m := by omega
        have ihk := ih k hklt hk1
        rw [hmk, runCount_two_mul hk1, ← ihk]
        rw [hdet_formula (2 * k), Hdet_rec (2 * k)]
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        rw [h1, h2]
        have hexp : (-1 : ℤ) ^ (2 * k - 1) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - 1) := by
          rw [← pow_add]
          have hadd : 2 * k - 1 + k = 2 * k + (k - 1) := by omega
          rw [hadd, pow_add, pow_mul]
          norm_num
        rw [hexp, mul_assoc]
      · set k := m / 2
        have hmk : m = 2 * k + 1 := by omega
        have hk1 : 1 ≤ k := by omega
        have hklt : k < m := by omega
        have ihk := ih k hklt hk1
        rw [hmk, runCount_two_mul_add_one hk1]
        rw [hdet_formula (2 * k + 1), Hdet_rec (2 * k + 1)]
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rw [h1, h2, hdet_formula (k + 1)]
        have h2k : (-1 : ℤ) ^ (2 * k + 1 - 1) = 1 := by
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this, pow_mul]; norm_num
        rw [h2k, one_mul]
        rw [hdet_formula k] at ihk
        by_cases hkeven : k % 2 = 0
        · simp only [hkeven, ↓reduceIte, pow_succ]
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          have hsign : (-1 : ℤ) ^ k = -(-1 : ℤ) ^ (k - 1) := by
            have hksucc : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hksucc, pow_succ]
            ring
          rw [hdiv, hsign]
          linarith
        · simp only [hkeven, ↓reduceIte, add_zero]
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          have hsign1 : (-1 : ℤ) ^ k = -(-1 : ℤ) ^ (k - 1) := by
            have hksucc : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hksucc, pow_succ]
            ring
          have hsign2 : (-1 : ℤ) ^ (k / 2 + 1) = -(-1 : ℤ) ^ (k / 2) := by
            rw [pow_succ]; ring
          rw [hdiv, ← mul_assoc, hsign1, hsign2]
          have hneg : (-(-1 : ℤ) ^ (k - 1)) * (-(-1 : ℤ) ^ (k / 2)) =
              (-1 : ℤ) ^ (k - 1) * (-1 : ℤ) ^ (k / 2) := by ring
          rw [hneg]
          exact ihk

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have hprod := signed_prod_eq (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hprod
  change 1 + (-1 : ℤ) ^ n * hdet (n + 1) * Hdet (n + 1) = 2 * ((runCount (n + 1) % 2 : ℕ) : ℤ)
  rw [hprod]
  rcases Nat.mod_two_eq_zero_or_one (runCount (n + 1)) with hpar | hpar
  · rw [hpar]
    have heven : Even (runCount (n + 1)) := Nat.even_iff.mpr hpar
    rw [heven.neg_one_pow]
    norm_num
  · rw [hpar]
    have hodd : Odd (runCount (n + 1)) := Nat.odd_iff.mpr hpar
    rw [hodd.neg_one_pow]
    norm_num
