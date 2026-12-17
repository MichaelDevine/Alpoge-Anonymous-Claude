module
public import Proofs.NumberField.NumberFieldMvpolyMatrix6
public import Proofs.Finset.FinsetSumLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_349
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

theorem coeff_eq_lem_109 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : aux_sym_3628 p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (aux_sym_2528 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_3790, WittVector.coeff_mk]
  rw [aux_sym_2528, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_4804.aux_sym_10411 {s m κ d t : ℕ} {h o : ℝ} {z : AuxStruct24 (aux_sym_9056 d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : aux_sym_4804 d (aux_sym_9056 d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : aux_sym_9056 d t * o ≤ h) (j : ℕ) :
    aux_sym_9676 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ (fun x => aux_sym_2211 (z x)) j + h ≤
      aux_sym_157 d s (aux_sym_9989 s d t) m κ j * aux_sym_17 (Algebra.norm ℤ (z (aux_sym_734 (aux_sym_9056 d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have aux_sym_5656 : (aux_sym_9056 d t : ℝ) = 22 * w := by rw [hw, aux_sym_9056]; push_cast; ring
    have el : (aux_sym_9989 s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, aux_sym_9989]; push_cast; ring
    have h_step_18751 : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have aux_sym_8600 : h = 22 * w * y := by rw [hy]; field_simp
    have h_step_29871 : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← aux_sym_5656]
      exact hr
    have hy0 : 0 ≤ y := ho.trans h_step_29871
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.aux_sym_7269 AuxStruct24.aux_decl_275 (by simp)
    have h2 := fd.aux_sym_7269 AuxStruct24.aux_sym_3389 (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [aux_sym_5656, ← hy] at h3 h4
    have aux_sym_8197 : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [aux_sym_5656, h_step_18751, aux_sym_8197] at h5
    have hT : (1 : ℝ) ≤ aux_sym_4230 m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold aux_sym_4230; positivity))
    have := aux_le_lem_9284 (S := aux_sym_2211 (z AuxStruct24.aux_decl_275) + aux_sym_2211 (z AuxStruct24.aux_sym_3389)) (a := aux_sym_2211 (z AuxStruct24.aux_decl_274) + aux_sym_2211 (z AuxStruct24.aux_sym_246))
      (N := aux_sym_17 (Algebra.norm ℤ (z AuxStruct24.aux_sym_18))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [aux_sym_9676, aux_sym_157, aux_sym_734]
    rw [Nat.cast_mul, Nat.cast_sub (aux_le_lem_7947 s d t), aux_sym_5656, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.aux_sym_7269 AuxStruct24.a (by simp)
    have h2 := fd.aux_sym_7269 AuxStruct24.b (by simp)
    have h3 := fd.aux_sym_7269 AuxStruct24.c (by simp)
    have h4 : (8 * d : ℝ) ≤ aux_sym_9056 d t := by exact_mod_cast aux_le_lem_5011 d t
    have := aux_le_lem_10255 (κ := κ) (G := aux_sym_4202 d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (aux_sym_4202 d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast aux_le_lem_10192 hd κ j) (by exact_mod_cast finset_sum_le_lem_11 hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.aux_sym_6833
    simp only [aux_sym_9676, aux_sym_157, aux_sym_734]
    rw [Finset.sum_range_succ]
    exact this

theorem aux_sym_229 : AuxNs1830 := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ h_step_55963 x h0 h1
  by_contra hcon
  have hL := aux_le_lem_4573 F
  have hN := le_of_number_field_lem_37 x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := aux_le_lem_6752 d t
  have hr' : (2 : ℝ) ≤ aux_sym_9056 d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * aux_sym_4157.finrankIdealLogDef_6 x +
      (aux_sym_9056 d t * (cF d (aux_sym_9056 d t) * aux_sym_7133 F) + J₀ * aux_sym_7133 F + Q * aux_sym_7133 F + aux_sym_7133 F) < aux_sym_4157.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [aux_sym_5446, aux_sym_7133]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (aux_sym_9056 d t) * aux_sym_7133 F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have h_step_6475 : 0 ≤ o := by rw [ho]; positivity
  have h_step_25441 : (J₀ : ℝ) ≤ J₀ * aux_sym_7133 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h_step_52295 : (Q : ℝ) ≤ Q * aux_sym_7133 F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have h_step_35628 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ aux_sym_9056 d t * o := mul_le_mul_of_nonneg_right hr' h_step_6475
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * aux_sym_4157.finrankIdealLogDef_6 x := by positivity
  have hδ : aux_sym_4157.finrankIdealLogDef_6 x ≤ (1 - 1 / (t + 2)) * aux_sym_4157.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (aux_sym_9056 d t) h_step_55963 hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_step_23650 : 1 ≤ h := by linarith
  have h_step_53698 : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have h_step_15218 : 0 < J := by linarith
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_le_lem_9070 s (aux_sym_9989 s d t) m κ hd hr
  have aux_sym_1630 : (50 * d : ℝ) ≤ aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ := by exact_mod_cast aux_sym_5555
  have h_step_23458 : ∀ y, 0 ≤ aux_sym_2211 (z y) / J := fun y => div_nonneg (aux_le_lem_8466 _) h_step_15218.le
  have aux_sym_10707 : ∀ y, aux_sym_17 (Algebra.norm ℤ (z y)) ≤ d * aux_sym_2211 (z y) := fun y => h_step_55963 ▸ finrank_norm_le_lem (z y)
  have aux_sym_6833 : aux_sym_17 (Algebra.norm ℤ (z AuxStruct24.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show aux_sym_2211 (z AuxStruct24.c) ≤ 2 * h by linarith [fd.aux_sym_7269 AuxStruct24.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [aux_sym_10707 AuxStruct24.c]
  have nm : aux_sym_17 (Algebra.norm ℤ (z AuxStruct24.m)) ≤ d * h :=
    (aux_sym_10707 AuxStruct24.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, h_step_41104, hkp, hσ, h_step_12634⟩ := hO F h_step_55963 J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (aux_sym_9056 d t) i)) (aux_sym_734 _) (aux_sym_157 d s (aux_sym_9989 s d t) m κ)
    (fun y => aux_sym_2211 (z y) / J) (aux_sym_9676 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ fun y => aux_sym_2211 (z y) / J)
    (Algebra.norm ℤ (z AuxStruct24.c) * Algebra.norm ℤ (z AuxStruct24.m)) (by linarith) (by change Q * aux_sym_7133 F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ h_step_15218.ne').ge, by
      rw [div_le_iff₀ h_step_15218]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((aux_lem_13069 hr i).1.trans aux_sym_5336), fun a => by
      have := mul_le_mul_of_nonneg_left (aux_lem_18970 (F := F) ((aux_lem_13069 hr i).2 a)) h_step_17208
      rw [coeff_map, eq_intCast]
      change Q * aux_sym_2211 _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨aux_sym_3657 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [aux_sym_734]; linarith
      | succ j => simp only [aux_sym_734]; linarith, aux_le_lem_7894 hd _ _ _ _ _ h_step_23458 j, by
      have h2 := fd.aux_sym_10411 (s := s) (m := m) (κ := κ) hd h_step_6475 (by linarith) j
      have h3 : 1 / (aux_sym_5822 d (aux_sym_9056 d t) s (aux_sym_9989 s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) h_step_15218]
        nlinarith
      rw [aux_eq_lem_15229 _ _ _ _ _ _ _ h_step_15218, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 h_step_15218.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((aux_le_lem_3195 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (aux_sym_9989 s d t) m κ d (aux_sym_9056 d t) _ hc hd hr (aux_le_lem_7947 s d t) le_rfl p hkp _ h_step_23458
  have aux_sym_9844 : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (AuxStruct24 (aux_sym_9056 d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => aux_sym_3790 p (fun _ : AuxStruct24 (aux_sym_9056 d t) × Fin d => m + 1) (aux_sym_1256.aux_sym_7932 p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => aux_sym_3790 p (fun _ : AuxStruct24 (aux_sym_9056 d t) × Fin d => m + 1) (aux_sym_1256.aux_sym_7932 p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [aux_sym_9844] at h_step_12634
  have hz := h_step_12634 _ hmem
  have aux_sym_10152 := coeff_ne_zero_lem (hσ (z AuxStruct24.c)) fun hdvd => h_step_41104 (hdvd.mul_right _)
  have aux_sym_2578 := coeff_ne_zero_lem (hσ (z AuxStruct24.m)) fun hdvd => h_step_41104 (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, coeff_eq_lem_109] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (aux_sym_10152 i)))
    (pow_ne_zero _ (pow_ne_zero _ (aux_sym_2578 i)))) hz

end aux_sym_5167.aux_sym_349
