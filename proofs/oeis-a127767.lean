import OMAStatements.S_oeis_a127767

-- The factorization follows the totient triangle proof in proofs/oeis-a127771.lean.
namespace OMA.CatalanTriangle

def band (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ := fun i j =>
  if j.val ≤ i.val ∧ i.val ≤ 2 * j.val then 1 else 0

lemma det_band (N : ℕ) : (band N).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    exact if_pos ⟨le_rfl, by omega⟩
  · intro i j hij
    have hlt : i.val < j.val := hij
    exact if_neg (fun h => (Nat.not_le_of_gt hlt) h.1)

lemma factorization (N : ℕ) : S_oeis_a127767.triangle N =
    Matrix.diagonal (fun i : Fin (N + 1) => (catalan i.val : ℚ)⁻¹) *
      (band N).map (Int.castRingHom ℚ) := by
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [S_oeis_a127767.triangle, band, Matrix.map_apply]
  split_ifs <;> simp

noncomputable def candidate (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  (band N)⁻¹ * Matrix.diagonal (fun i : Fin (N + 1) => (catalan i.val : ℤ))

lemma inverse_eq (N : ℕ) :
    (S_oeis_a127767.triangle N)⁻¹ = (candidate N).map (Int.castRingHom ℚ) := by
  have hband : band N * (band N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_band]; exact isUnit_one)
  apply Matrix.inv_eq_right_inv
  rw [factorization, candidate, Matrix.map_mul (f := Int.castRingHom ℚ), Matrix.mul_assoc,
    ← Matrix.mul_assoc ((band N).map (Int.castRingHom ℚ)),
    ← Matrix.map_mul (f := Int.castRingHom ℚ), hband,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
    Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  have hc : catalan k.val ≠ 0 := by
    intro hz
    have h := succ_mul_catalan_eq_centralBinom k.val
    rw [hz, mul_zero] at h
    exact (Nat.centralBinom_pos k.val).ne' h.symm
  have hcq : (catalan k.val : ℚ) ≠ 0 := by exact_mod_cast hc
  simp [hcq]

end OMA.CatalanTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a127767.main := by
  intro N i j
  exact ⟨CatalanTriangle.candidate N i j, by rw [CatalanTriangle.inverse_eq]; rfl⟩
