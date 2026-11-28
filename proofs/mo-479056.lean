import OMAStatements.S_mo_479056

/-!
# A power-preserving diffraction matrix on reciprocal grids

A normalized discrete Fourier transform between two diagonal phase masks
gives the sampled optical kernel. Reversing the sample weights gives a
left-endpoint quadrature of the aperture integral at each detector row.
The reciprocal sampling relation also appears in equations (5)–(7) of
Mas et al., Optics Communications 164 (1999), 233–245.
-/

namespace OMA.S_mo_479056

open Filter MeasureTheory Set
open scoped Topology BigOperators

noncomputable def sampledMatrix (far : Bool) (s L a b : ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun k j =>
  (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
    phase (angle far s (outputPoint b s L k.val) (inputPoint a L n j))

noncomputable def rowAngle (far : Bool) (s x a : ℝ) : ℝ :=
  (if far then 0 else Real.pi * x ^ 2 / s) - 2 * Real.pi * x * a / s - Real.pi / 4

noncomputable def colAngle (s b a y : ℝ) : ℝ :=
  Real.pi * y ^ 2 / s - 2 * Real.pi * b * (y - a) / s

theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  simp [phase, add_mul, Complex.exp_add]

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_angle_reciprocal_grid (far : Bool) (s L N a b j k : ℝ)
    (hs : 0 < s) (hL : 0 < L) (hN : 0 < N) :
    phase (angle far s (b + k * s / L) (a + j * L / N)) =
      phase (rowAngle far s (b + k * s / L) a) * phase (-(2 * Real.pi * k * j / N)) *
        phase (colAngle s b a (a + j * L / N)) := by
  rw [← phase_add, ← phase_add]
  congr 1
  unfold angle rowAngle colAngle
  cases far <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hs.ne', hL.ne', hN.ne'] <;> ring

namespace FresnelUnitary

noncomputable def normalizedDFT (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun k j ↦ (Real.sqrt ((n+1 : ℕ) : ℝ) : ℂ)⁻¹ *
    Complex.exp (((-(2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / ((n+1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)

private theorem exponential_eq_char (n : ℕ) (k j : Fin (n+1)) :
    Complex.exp (((-(2 * Real.pi * (k.val : ℝ) * (j.val : ℝ) / ((n+1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ZMod.stdAddChar (-(ZMod.finEquiv (n+1) j * ZMod.finEquiv (n+1) k)) := by
  have hz : ((-((j.val : ℤ) * (k.val : ℤ)) : ℤ) : ZMod (n+1)) =
      -(ZMod.finEquiv (n+1) j * ZMod.finEquiv (n+1) k) := by
    push_cast
    rw [show (j.val : ZMod (n+1)) = ZMod.finEquiv (n+1) j from
        ZMod.natCast_zmod_val (n := n+1) (ZMod.finEquiv (n+1) j),
        show (k.val : ZMod (n+1)) = ZMod.finEquiv (n+1) k from
        ZMod.natCast_zmod_val (n := n+1) (ZMod.finEquiv (n+1) k)]
  rw [← hz, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private theorem star_char {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  change (starRingEnd ℂ : ℂ →+* ℂ) (ZMod.toCircle a : ℂ) = (ZMod.toCircle (-a) : ℂ)
  rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

private theorem orthogonality {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (t*k) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem normalizedDFT_unitary (n : ℕ) :
    (normalizedDFT n).conjTranspose * normalizedDFT n = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, normalizedDFT, exponential_eq_char, star_mul',
    star_inv₀, Complex.star_def, Complex.conj_ofReal]
  let a : ℂ := (Real.sqrt ((n+1 : ℕ) : ℝ) : ℂ)⁻¹
  let x := ZMod.finEquiv (n+1) i
  let y := ZMod.finEquiv (n+1) j
  change (∑ k : ZMod (n+1), a * star (ZMod.stdAddChar (-(x*k))) *
    (a * ZMod.stdAddChar (-(y*k)))) = _
  have hs (k : ZMod (n+1)) : a * star (ZMod.stdAddChar (-(x*k))) *
      (a * ZMod.stdAddChar (-(y*k))) = (a*a) * ZMod.stdAddChar ((x-y)*k) := by
    rw [star_char, neg_neg, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hs]
  rw [← Finset.mul_sum, orthogonality]
  by_cases hij : i = j
  · subst j
    change (a*a) * (if x-x=0 then ((n+1 : ℕ) : ℂ) else 0) = _
    simp only [sub_self, ↓reduceIte]
    have hsqrt : (Real.sqrt ((n+1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((n+1 : ℕ) : ℝ) : ℂ)
        = ((n+1 : ℕ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (show 0 ≤ ((n+1 : ℕ) : ℝ) by positivity)
    dsimp [a]
    rw [← mul_inv_rev, hsqrt]
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
  · have hxy : x ≠ y := (ZMod.finEquiv (n+1)).injective.ne hij
    simp [sub_ne_zero.mpr hxy, hij]

theorem chirped_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U.conjTranspose * U = 1)
    (r c : ι → ℂ) (hr : ∀ i, star (r i) * r i = 1) (hc : ∀ i, star (c i) * c i = 1) :
    let V : Matrix ι ι ℂ := fun i j ↦ r i * U i j * c j
    V.conjTranspose * V = 1 := by
  intro V
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
  have hs (k : ι) : star (V k i) * V k j = (star (c i) * c j) * (star (U k i) * U k j) := by
    change star (r k * U k i * c i) * (r k * U k j * c j) = _
    simp only [star_mul']
    calc
      _ = (star (r k) * r k) * ((star (c i) * c j) * (star (U k i) * U k j)) := by ring
      _ = _ := by rw [hr, one_mul]
  simp_rw [hs]
  rw [← Finset.mul_sum, h]
  by_cases h' : i = j
  · subst j
    simpa only [↓reduceIte, mul_one] using hc i
  · simp [h']

end FresnelUnitary

private theorem star_phase_mul_phase (t : ℝ) : star (phase t) * phase t = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp

theorem sampledMatrix_unitary (far : Bool) (s L a b : ℝ) (hs : 0 < s) (hL : 0 < L)
    (n : ℕ) :
    (sampledMatrix far s L a b n).conjTranspose * sampledMatrix far s L a b n = 1 := by
  let r (k : Fin (n + 1)) := phase (rowAngle far s (outputPoint b s L k.val) a)
  let c (j : Fin (n + 1)) := phase (colAngle s b a (inputPoint a L n j))
  have hentries : sampledMatrix far s L a b n =
      (fun k j => r k * FresnelUnitary.normalizedDFT n k j * c j) := by
    funext k j
    simp only [sampledMatrix, r, c, outputPoint, inputPoint, ← mul_div_assoc]
    rw [phase_angle_reciprocal_grid far s L (n + 1 : ℕ) a b j.val k.val hs hL (by positivity)]
    unfold FresnelUnitary.normalizedDFT phase
    ring
  rw [hentries]
  exact FresnelUnitary.chirped_unitary _ (FresnelUnitary.normalizedDFT_unitary n) r c
    (fun k => star_phase_mul_phase _) (fun j => star_phase_mul_phase _)

/-- Left-endpoint quadrature on a fixed aperture, with error bounded by the aperture length times the maximum variation within a cell. -/
theorem aperture_riemann_sum (a L : ℝ) (hL : 0 < L) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Icc a (a + L))) :
    Tendsto (fun n : ℕ => ((L / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      ∑ j : Fin (n+1), g (a + (j.val : ℝ) * (L / ((n+1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ y in a..a+L, g y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (2 * L)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  have hm : Tendsto (fun n : ℕ => L / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := L)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hm.eventually_lt_const hδ] with n hn
  let d := L / ((n+1 : ℕ) : ℝ)
  let p := fun j : ℕ => a + (j : ℝ) * d
  have hd : 0 < d := div_pos hL (by positivity)
  have htotal : ((n+1 : ℕ) : ℝ) * d = L := by
    dsimp [d]; field_simp
  have p0 : p 0 = a := by simp [p]
  have pend : p (n+1) = a+L := congrArg (a + ·) htotal
  have pmono : Monotone p := fun i j h => by
    dsimp [p]
    gcongr
  have plen (k : ℕ) : p (k+1) - p k = d := by simp [p]; ring
  have hpa (k : ℕ) : a ≤ p k := p0 ▸ pmono (Nat.zero_le k)
  have hpL {k : ℕ} (hk : k ≤ n+1) : p k ≤ a+L := pend ▸ pmono hk
  have hstep (k : ℕ) : p k ≤ p (k+1) := pmono (Nat.le_succ k)
  have hint (k : ℕ) (hk : k < n+1) : IntervalIntegrable g volume (p k) (p (k+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hstep k)]
    exact hg.mono (Icc_subset_Icc (hpa k) (hpL hk))
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [p0, pend] at hsplit
  have hcell (k : ℕ) (hk : k < n+1) :
      ‖(d : ℂ) * g (p k) - ∫ y in p k..p (k+1), g y‖ ≤ η * d := by
    have hconst : (∫ _ in p k..p (k+1), g (p k)) = (d : ℂ) * g (p k) := by
      rw [intervalIntegral.integral_const, plen, Complex.real_smul]
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk)]
    calc
      _ ≤ η * |p (k+1) - p k| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro y hy
        rw [uIoc_of_le (hstep k)] at hy
        have hdist : dist (p k) y < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
          linarith [plen k, hy.2, show d < δ from hn]
        simpa only [dist_eq_norm] using
          (hc _ ⟨hpa k, hpL hk.le⟩ _ ⟨(hpa k).trans hy.1.le, hy.2.trans (hpL hk)⟩ hdist).le
      _ = _ := by rw [plen, abs_of_pos hd]
  change dist ((d : ℂ) * ∑ j : Fin (n+1), g (p j.val)) _ < ε
  rw [dist_eq_norm, Fin.sum_univ_eq_sum_range (fun j => g (p j)),
    Finset.mul_sum, ← hsplit, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖(d : ℂ) * g (p k) - ∫ y in p k..p (k+1), g y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n+1), η * d :=
      Finset.sum_le_sum fun k hk => hcell k (Finset.mem_range.mp hk)
    _ = η * L := by
      simpa [Finset.sum_const, nsmul_eq_mul, mul_left_comm] using (congrArg (η * ·) htotal)
    _ < ε := by
      dsimp [η]
      field_simp
      nlinarith

lemma continuous_kernel (far : Bool) (s x : ℝ) : Continuous (kernel far s x) := by
  unfold kernel phase angle
  fun_prop

/-- In physical field units each row is exactly a left-endpoint quadrature. -/
lemma outputField_sampledMatrix (far : Bool) (s L a b : ℝ) (n : ℕ)
    (f : ℝ → ℂ) (k : Fin (n + 1)) :
    outputField a L s n (sampledMatrix far s L a b n) f k =
      ((L / (n + 1 : ℕ) : ℝ) : ℂ) * ∑ j : Fin (n + 1),
        kernel far s (outputPoint b s L k.val) (inputPoint a L n j) * f (inputPoint a L n j) := by
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsqrt : (Real.sqrt (n + 1 : ℕ) : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hN.le
  have hscale :
      ((L / Real.sqrt (n + 1 : ℕ) / Real.sqrt s : ℝ) : ℂ) * (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ =
      ((L / (n + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt s : ℂ)⁻¹ := by
    push_cast
    push_cast at hsqrt
    rw [← hsqrt]
    ring
  unfold outputField Matrix.mulVec dotProduct
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sampledMatrix, kernel, ← mul_assoc, hscale]

lemma sampledMatrix_tendsto (far : Bool) (s L a b : ℝ) (hL : 0 < L)
    (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc a (a + L))) (k : ℕ) :
    Tendsto (fun n : ℕ =>
      outputField a L s (n + k) (sampledMatrix far s L a b (n + k)) f ⟨k, by omega⟩)
      atTop (𝓝 (∫ y in a..a + L, kernel far s (outputPoint b s L k) y * f y)) := by
  simp only [outputField_sampledMatrix]
  exact (aperture_riemann_sum a L hL _ ((continuous_kernel far s _).continuousOn.mul hf)).comp
    (tendsto_add_atTop_nat k)

end OMA.S_mo_479056

open OMA.S_mo_479056

theorem OMA.solution : type_of% @OMA.S_mo_479056.main := by
  intro far s L a b hs hL
  exact ⟨sampledMatrix far s L a b, sampledMatrix_unitary far s L a b hs hL,
    sampledMatrix_tendsto far s L a b hL⟩
