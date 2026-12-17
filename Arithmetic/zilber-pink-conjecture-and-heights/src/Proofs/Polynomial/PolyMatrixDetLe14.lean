module
public import Proofs.Polynomial.PolyMatrixDetIff9

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem aux_le_lem_9353 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    𝔟.auxDef_6872 g c ≤ h_step_20252.auxDef_6872 g c := by
  unfold AuxNs4727.auxDef_6872 AuxNs4727.aux_decl_164
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (AuxStruct26.Sub.aux_lem_91 _ (inf_le_inf_right _ (AuxNs4727.le_of_matrix_lem_142 h g _))) _

private theorem aux_eq_lem_2371 {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (aux_sym_3244 A).map (aux_sym_271 K n j) = A j := by
  refine le_antisymm (aux_le_lem_9455 fun w hw => ?_) (aux_le_lem_9455 fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := iff_of_matrix_lem_36.1 hw
    rw [aux_eq_lem_2388]; exact (aux_iff_lem_857 A x).1 hx j
  · refine iff_of_matrix_lem_36.2
      ⟨Pi.single j w, (aux_iff_lem_857 A _).2 fun i => ?_, by rw [aux_eq_lem_2388, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem aux_lem_15493 (hg : g.det ≠ 0) (c : AuxNs66 M) (S : M.Sub Unit) : (AuxNs4727.const S).auxDef_6872 g c =
    c.aux_decl_958 Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ aux_sym_212 c.z m) ⊔ aux_sym_212 c.z (m + 1)) ⊓ aux_sym_212 c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (AuxNs4727.const S).aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold AuxNs4727.aux_decl_164
    rw [AuxNs4727.aux_eq_lem_8431 S hg, aux_eq_lem_2707, aux_eq_lem_2371]
    simp [hf, aux_sym_212]
  rw [i_sup_eq_of_matrix_lem_2, i_sup_eq_lem_53, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [aux_eq_lem_14655 c.aux_sym_3811 (by omega)]; simp
    · simp only [hf]; rw [aux_eq_lem_14655 c.int (by omega), aux_eq_lem_14655 c.int (by omega)]; simp

section Cells
variable {c c' : AuxNs66 M} {m : ℤ} (hz : c'.z = c.z.aux_sym_366 m) (hz' : c'.z' = c.z'.aux_sym_366 (-m))
include hz hz'

omit hz' in
private theorem aux_eq_lem_11263 (k : ℤ) : aux_sym_212 c'.z k = aux_sym_212 c.z (k - m) := by
  simp only [aux_sym_212, hz, aux_sym_6440.aux_sym_3903, Int.cast_sub]

omit hz in
private theorem aux_eq_lem_6094 (k : ℤ) : aux_sym_212 c'.z' k = aux_sym_212 c.z' (k + m) := by
  simp only [aux_sym_212, hz', aux_sym_6440.aux_sym_3903, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem aux_eq_lem_11397 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    aux_sym_3054 s n N = aux_sym_3054 s' n N' := by
  unfold aux_sym_3054; congr 1; funext i; exact h i

theorem eq_of_det_lem_10 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) : aux_sym_124 𝔟 g c' = aux_sym_124 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : aux_sym_124 𝔟 g c' = aux_sym_124 𝔟 g c := by
    rw [← aux_lem_19918 𝔟 hg h₀ h₁, ← aux_lem_19918 𝔟 hg h₂ h₃]
    have e (k : ℤ) : aux_sym_3054 (aux_sym_212 c'.z) n k = aux_sym_3054 (aux_sym_212 c.z) n (k - m) :=
      aux_eq_lem_11397 fun i => by rw [aux_eq_lem_11263 hz]; congr 1; ring
    have e₃ : aux_decl_431 c' n N = aux_decl_431 c n (N - m) :=
      aux_eq_lem_11397 fun i => by simp only [aux_eq_lem_11263 hz, aux_eq_lem_6094 hz']; ring_nf
    unfold lead aux_decl_349; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem aux_eq_lem_8729 (S : M.Sub Unit) : (swap c').aux_decl_958 Unit S = (swap c).aux_decl_958 Unit S := by
  rw [i_sup_eq_lem_53, i_sup_eq_lem_53]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, aux_eq_lem_11263 hz, aux_eq_lem_6094 hz']
  ring_nf

theorem eq_of_det_lem_54 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) : 𝔟.auxDef_6872 g c' = 𝔟.auxDef_6872 g c := by
  rw [eq_of_matrix_lem_95, eq_of_matrix_lem_95, eq_of_det_lem_10 hz hz' hg, aux_eq_lem_8729 hz hz']
end Cells

theorem eq_of_det_lem_43 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {c c' : AuxNs66 M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.auxDef_6872 g c' = 𝔟.auxDef_6872 g c :=
  eq_of_det_lem_54 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem aux_lem_27911 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {c : AuxNs66 M} (hz : c.z = 0) : 𝔟.auxDef_6872 g c =
    𝔟.aux_sym_347 (aux_sym_1536 g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : AuxNs66 M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.aux_sym_2786, by rw [hz]; exact AuxNs2652.aux_sym_256⟩, rfl, rfl, rfl⟩
  rw [eq_of_det_lem_43 hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, h_step_19063, hi⟩ := c₀
  have hi' := AuxNs66.aux_sym_3811 ⟨z, z', R, h_step_19063, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := aux_eq_lem_2388 (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.aux_decl_164 g z 0 0 = 𝔟.aux_sym_347 (aux_sym_1536 g) := by
    rw [← AuxNs4727.aux_eq_lem_3651 𝔟 hg]
    refine le_antisymm (aux_le_lem_9455 fun w hw => ?_) (aux_le_lem_9455 fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (aux_iff_lem_1234 (j := ⟨0, by omega⟩)).1 hw
      rw [aux_eq_lem_14655 hi (by simp), aux_sym_7702, sub_eq_zero] at hw
      exact iff_of_matrix_lem_36.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := iff_of_matrix_lem_36.1 hw
      refine (aux_iff_lem_1234 (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [aux_eq_lem_2535 hi (by simp)]; exact aux_mem_lem_1218 _
      · rw [aux_eq_lem_14655 hi (by simp), aux_sym_7702, e₀]; exact sub_self _
  unfold AuxNs4727.auxDef_6872; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section AuxNs6727
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem aux_mem_lem_1265 (h : ∀ k < i, y k ∈ U) : aux_sym_47 M.W T y i - T i i • y i ∈ U := by
  rw [aux_sym_9294, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem aux_mem_lem_1979 (h : ∀ k ≤ i, y k ∈ U) : aux_sym_47 M.W T y i ∈ U := by
  simpa using U.add_mem (aux_mem_lem_1265 hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end AuxNs6727

private theorem coeff_le_of_matrix_lem {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    matrixDef_277 τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (polyMatrixDef_9 τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : polyMatrixDef_9 τ 0 = C (τ 0 0) * X := by simp [polyMatrixDef_9, h]
  simp only [matrixDef_277, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem aux_le_lem_5506 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : AuxNs4727 M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.aux_decl_164 (τ * g) z R j ≤ 𝔟.aux_decl_164 g z R j :=
        by
  have h_step_55153 : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold AuxNs4727.aux_decl_164
  refine sup_le ?_ le_sup_right
  have hmono := AuxNs4727.aux_mono_lem_112 𝔟 h_step_55153 (2 * R + 1)
  rw [AuxNs4727.aux_sym_3864, inf_comm, aux_sym_7861.i_sup_eq_lem_11 hmono.directed_le, aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_le fun e => (AuxStruct26.Sub.aux_lem_91 _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine aux_le_lem_9455 fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := iff_of_matrix_lem_36.1 hw
  set T := matrixDef_277 τ (e + (2 * R + 1)) with h_step_51921
  replace ha : aux_sym_47 M.W (matrixDef_277 g _) (aux_sym_47 M.W T a) ∈ (𝔟.b _).1 := by rwa [aux_sym_2966, ← eq_of_matrix_lem_552]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [h_step_51921, coeff_le_of_matrix_lem h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with h_step_12036
  have hc : c ≠ 0 := by
    simp [h_step_12036, h_step_51921, coeff_le_of_matrix_lem h, coeff_zero_eq_eval_zero, polyMatrixDef_9, hτ]
  have hx : ∀ i : Fin (2 * R + 1), aux_sym_47 M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [aux_sym_6670 hE]
  have h_step_36541 : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).aux_sym_241 :=
    fun i => by rw [← hx]; exact (aux_iff_lem_857 _ _).1 hxD i
  have aux_sym_5807 : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), aux_sym_47 M.W (trunc K _ _) (aux_sym_47 M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).aux_sym_241 := fun i => by
    rw [aux_sym_6670 hE]; beta_reduce
    refine aux_mem_lem_1979 hT fun k hk => ?_
    exact aux_lem_11169 (z.anti (aux_sym_5807 k i hk)) (h_step_36541 ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : aux_sym_47 M.W T a J - c • a J ∈ (z.step (R - j + 1)).aux_sym_241 := by
    refine aux_mem_lem_1265 hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := h_step_36541 ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact aux_lem_11169 (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : aux_sym_47 M.W (trunc K _ _) (aux_sym_47 M.W T a) ∈ (𝔟.aux_sym_3864 g (2 * R + 1)).1 := by
    rw [AuxNs4727.aux_sym_3864]
    exact AuxStruct26.Sub.aux_iff_lem_16.1 (le_iSup (fun e' => ((𝔟.b e').aux_sym_254 (matrixDef_277 g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (AuxStruct26.Sub.aux_sym_206.2 ⟨_, AuxStruct26.Sub.iff_of_matrix_lem.2 ha, rfl⟩)
  unfold AuxNs4727.aux_decl_164
  rw [aux_eq_lem_2388, hx]
  refine aux_iff_lem_1491.2 ⟨aux_sym_47 M.W (aux_sym_271 K _ j) (c⁻¹ • aux_sym_47 M.W (trunc K _ _) (aux_sym_47 M.W T a)) (),
    iff_of_matrix_lem_36.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (aux_iff_lem_857 _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [aux_eq_lem_2388, Pi.smul_apply, aux_sym_6670 hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem eq_of_matrix_det_lem_40 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M) : 𝔟.auxDef_6872 g' c = 𝔟.auxDef_6872 g c := by
  have aux_sym_9805 {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (aux_sym_6589 : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.aux_decl_164 v c.z c.R j ≤ 𝔟.aux_decl_164 u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have aux_sym_3145 : (v * u⁻¹) 0 1 = 0 := by
      have aux_sym_10642 : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [aux_sym_10642, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have aux_sym_6395 : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using aux_le_lem_5506 aux_sym_3145 aux_sym_6395 hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold AuxNs4727.auxDef_6872
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (aux_sym_9805 hg hg' h j) (aux_sym_9805 hg' hg h' j))

end aux_sym_10033.AuxNs1315
end aux_sym_4249
