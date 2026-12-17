import Proofs.MvPolynomial.MvpolyMatrixDet5

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ}

theorem aux_sym_5128.aux_sym_233 {M : ℕ} (h : aux_sym_5128 g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem aux_sym_5128.aux_sym_105 {M : ℕ} (h : aux_sym_5128 g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem aux_decl_324 (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_8610 : complexSumDef_34) {M : ℕ} (hM : aux_sym_5128 g M) (c : aux_sym_6119 g M) :
    ∃ z : (aux_sym_6119 g M × aux_sym_6119 g M × aux_sym_6119 g M) × (Fin 4 → aux_sym_6119 g M) → ℂ, ∀ v ∈ aux_sym_7103 g, ∀ s t : aux_sym_2711 g,
      aux_sym_3296 M c (aux_sym_3994 s) v * aux_sym_4578 M 0 0 (aux_sym_3994 t) v * aux_sym_4578 M 0 (fun i => c i) 1 v * aux_sym_8380 M v =
      ∑ d, z d * (aux_sym_3296 M (d.2 0) (aux_sym_3994 ((1 / 2 : ℂ) • (s + t))) v * aux_sym_3296 M (d.2 1) (aux_sym_3994 ((1 / 2 : ℂ) • (s + t))) v *
        (aux_sym_3296 M (d.2 2) (aux_sym_3994 ((1 / 2 : ℂ) • (s - t))) v * aux_sym_3296 M (d.2 3) (aux_sym_3994 ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := aux_sym_1193 g M 0 0 hM.aux_sym_233 hM.aux_sym_105
  obtain ⟨aux_sym_7014, p1, h1⟩ := aux_sym_1193 g M 0 (fun i => c i) hM.aux_sym_233 hM.aux_sym_105
  have : ∀ a : aux_sym_6119 g M × aux_sym_6119 g M × aux_sym_6119 g M, ∃ Z : (Fin 4 → aux_sym_6119 g M) → ℂ, ∀ v ∈ aux_sym_7103 g, ∀ s t : aux_sym_2711 g,
      aux_sym_3296 M c (aux_sym_3994 s) v * (z0 a.1 * aux_sym_3296 M a.1 (aux_sym_3994 t) v) * (aux_sym_7014 a.2.1 * aux_sym_3296 M a.2.1 1 v) * (z0 a.2.2 * aux_sym_3296 M a.2.2 1 v) =
      ∑ d, Z d * (aux_sym_3296 M (d 0) (aux_sym_3994 ((1 / 2 : ℂ) • (s + t))) v * aux_sym_3296 M (d 1) (aux_sym_3994 ((1 / 2 : ℂ) • (s + t))) v *
        (aux_sym_3296 M (d 2) (aux_sym_3994 ((1 / 2 : ℂ) • (s - t))) v * aux_sym_3296 M (d 3) (aux_sym_3994 ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * aux_sym_7014 b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination aux_sym_3296 M c (aux_sym_3994 s) v * aux_sym_3296 M a (aux_sym_3994 t) v * aux_sym_3296 M b 1 v * aux_sym_3296 M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, aux_sym_5944⟩ := aux_sym_8610 g M ![c, a, b, e] hM.aux_sym_233 hM.aux_sym_105 fun i => by
        have aux_sym_5336 := p0 a h.1.1 i
        have aux_sym_5555 := p1 b h.1.2 i
        have aux_sym_3657 := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at aux_sym_5336 aux_sym_3657 ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * aux_sym_7014 b * z0 e * Z d, fun v aux_sym_6589 s t => ?_⟩
      have k : aux_sym_3296 M c (aux_sym_3994 s) v * aux_sym_3296 M a (aux_sym_3994 t) v * aux_sym_3296 M b 1 v * aux_sym_3296 M e 1 v = _ := aux_sym_5944 v aux_sym_6589 s t
      simp only [mul_assoc (z0 a * aux_sym_7014 b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z aux_sym_5944 using this
  refine ⟨fun d => Z d.1 d.2, fun v aux_sym_6589 s t => ?_⟩
  rw [Fintype.sum_prod_type, aux_sym_8380, h0 _ (aux_lem_20040 aux_sym_7527 t) v aux_sym_6589, h1 _ (complex_lem_246 aux_sym_7527) v aux_sym_6589, h0 _ (complex_lem_246 aux_sym_7527) v aux_sym_6589]
  simp only [← aux_sym_5944 _ v aux_sym_6589 s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def aux_sym_9856 (w : aux_sym_2711 g) (v : complexDef_360 g) (u : aux_sym_2711 g) : ℂ := u ⬝ᵥ (aux_sym_5487 M v)⁻¹ *ᵥ w
def aux_decl_129 (w : aux_sym_2711 g) (v : complexDef_360 g) : ℂ := w ⬝ᵥ aux_sym_260 M v *ᵥ w
def aux_sym_7117 (μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) (w : aux_sym_2711 g) (v : complexDef_360 g) : ℕ → ℂ → ℂ := aux_decl_181 (aux_decl_129 M w v) (aux_sym_8380 M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (aux_sym_5487 M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (aux_sym_5487 M v)⁻¹ *ᵥ w)) v
def aux_sym_9913 (w : aux_sym_2711 g) (v : complexDef_360 g) : ℕ → aux_sym_2711 g → ℂ
  | 0 => 1
  | 1 => aux_sym_9856 M w v
  | 2 => fun u => aux_sym_9856 M w v u ^ 2 - aux_decl_129 M w v * 1
  | 3 => fun u => aux_sym_9856 M w v u ^ 3 - 3 * aux_decl_129 M w v * aux_sym_9856 M w v u
  | _ + 4 => fun u => aux_sym_9856 M w v u ^ 4 - 6 * aux_decl_129 M w v * aux_sym_9856 M w v u ^ 2 + 3 * aux_decl_129 M w v ^ 2 * 1
variable {M}
theorem aux_lem_21116 (aux_sym_7527 : convexComplexExpDef) (w : aux_sym_2711 g) (v : complexDef_360 g) : ∀ k, AuxNs790 (aux_sym_9913 M w v k)
  | 0 => complex_lem_246 aux_sym_7527
  | 1 => aux_lem_6956 aux_sym_7527 _
  | 2 => of_complex_lem_841 aux_sym_7527 (of_complex_lem_53 aux_sym_7527 (aux_lem_6956 aux_sym_7527 _) 2) (of_complex_lem_737 aux_sym_7527 _)
  | 3 => of_complex_lem_841 aux_sym_7527 (of_complex_lem_53 aux_sym_7527 (aux_lem_6956 aux_sym_7527 _) 3) (aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (aux_lem_6956 aux_sym_7527 _))
  | _ + 4 => aux_sym_5575 aux_sym_7527 (of_complex_lem_841 aux_sym_7527 (of_complex_lem_53 aux_sym_7527 (aux_lem_6956 aux_sym_7527 _) 4) (aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (of_complex_lem_53 aux_sym_7527 (aux_lem_6956 aux_sym_7527 _) 2)))
      (of_complex_lem_737 aux_sym_7527 _)

theorem eq_of_complex_lem_27 (aux_sym_7527 : convexComplexExpDef) {μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (hμ : AuxNs1027 μ) (w : aux_sym_2711 g) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_7103 g) (k : ℕ)
    (hk : k < 5) : aux_sym_7117 M μ w v k 0 = μ (aux_sym_9913 M w v k) v / aux_sym_8380 M v := by
  have y : AuxNs790 (aux_sym_9856 M w v) := aux_lem_6956 aux_sym_7527 _
  have c := fun z => of_complex_lem_737 (g := g) aux_sym_7527 z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [aux_sym_7117, aux_decl_181, aux_sym_9913, o]
  · simp only [aux_sym_7117, aux_decl_181, aux_sym_9913]; simp; rfl
  · simp only [aux_sym_9913]
    rw [hμ.sub' aux_sym_7527 aux_sym_6589 (of_complex_lem_53 aux_sym_7527 y 2) (c _), hμ.aux_sym_828]
    simp only [aux_sym_7117, aux_decl_181, aux_sym_9856]; simp [sub_eq_add_neg]
  · simp only [aux_sym_9913]
    rw [hμ.sub' aux_sym_7527 aux_sym_6589 (of_complex_lem_53 aux_sym_7527 y 3) (aux_lem_23421 aux_sym_7527 (c _) y), hμ.aux_sym_828]
    simp only [aux_sym_7117, aux_decl_181]; simp [sub_eq_add_neg]; rfl
  · simp only [aux_sym_9913]
    rw [hμ.add' aux_sym_6589 (of_complex_lem_841 aux_sym_7527 (of_complex_lem_53 aux_sym_7527 y 4) (aux_lem_23421 aux_sym_7527 (c _) (of_complex_lem_53 aux_sym_7527 y 2))) (c _),
      hμ.sub' aux_sym_7527 aux_sym_6589 (of_complex_lem_53 aux_sym_7527 y 4) (aux_lem_23421 aux_sym_7527 (c _) (of_complex_lem_53 aux_sym_7527 y 2)), hμ.aux_sym_828, hμ.aux_sym_828]
    simp only [aux_sym_7117, aux_decl_181, aux_sym_9856]; simp [sub_eq_add_neg]

theorem sum_eq_lem_410 (w : aux_sym_2711 g) (v : complexDef_360 g) (u : aux_sym_2711 g) : aux_sym_9856 M w v u = ∑ i, w i * aux_sym_10534 M v i u := by
  rw [aux_sym_9856, dotProduct_mulVec, dotProduct_comm]; rfl

theorem aux_ne_zero_lem_332 (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) (c : aux_sym_6975 g → ℕ) : aux_sym_4578 M 0 c 1 v ≠ 0 := by
  simpa [aux_sym_2758] using ((aux_sym_4847 g M hM).2.2 v aux_sym_6589).1 none none c

theorem aux_eq_zero_lem_581 (aux_sym_7527 : convexComplexExpDef) (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) (w : aux_sym_2711 g) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g) :
    aux_sym_4578 M 0 0 (aux_sym_9913 M w v 2) v = 0 := by
  have hH := aux_mem_lem_1557 aux_sym_7527 aux_sym_6589
  have f := aux_lem_19156 aux_sym_7527 hM 0 0
  have h0 : aux_sym_8380 M v ≠ 0 := aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0
  set W := (aux_sym_5487 M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => aux_sym_9856 M w v u ^ 2) = fun u : aux_sym_2711 g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [aux_sym_9856, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : aux_decl_129 M w v = W ⬝ᵥ aux_decl_370 M v *ᵥ W := by
    rw [aux_decl_129, aux_sym_260, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [aux_sym_9913]
  rw [f.sub' aux_sym_7527 hH (of_complex_lem_53 aux_sym_7527 (show AuxNs790 (aux_sym_9856 M w v) from aux_lem_6956 aux_sym_7527 _) 2) (of_complex_lem_737 aux_sym_7527 _), f.aux_sym_828, e1,
    f.aux_sym_39 aux_sym_7527 hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => aux_lem_23421 aux_sym_7527 (aux_lem_2488 aux_sym_7527 p.1) (aux_lem_2488 aux_sym_7527 p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * aux_sym_8380 M v
  simp only [dotProduct, mulVec, aux_decl_370, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem aux_lem_16585 (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_8610 : complexSumDef_34) (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) (w : aux_sym_2711 g) (c : aux_sym_6119 g M) (k : ℕ) (hk : k < 5) :
    aux_sym_360 (aux_sym_4184 M) 90 fun v => aux_sym_3296 M c (aux_sym_9913 M w v k) v / aux_sym_8380 M v := by
  let a : aux_sym_6119 g M → ℕ → complexDef_360 g → ℂ := fun c k v => aux_sym_7117 M (aux_sym_3296 M c) w v k 0
  have aux_sym_10896 : ∀ c k, k < 5 → ∀ v ∈ aux_sym_6687 g, a c k v = aux_sym_3296 M c (aux_sym_9913 M w v k) v / aux_sym_8380 M v := fun c k hk v aux_sym_6589 =>
    eq_of_complex_lem_27 aux_sym_7527 (aux_lem_10128 aux_sym_7527 M c) w (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) k hk
  have a0 : ∀ c, aux_sym_360 (aux_sym_4184 M) 1 (a c 0) := fun c => (aux_sym_360.aux_sym_353 (φ := aux_sym_4184 M) (Sum.inl c)).congr fun v aux_sym_6589 => aux_sym_10896 c 0 (by norm_num) v aux_sym_6589
  have a1 : ∀ c, aux_sym_360 (aux_sym_4184 M) 1 (a c 1) := fun c =>
    (aux_sym_360.aux_sym_39 Finset.univ fun i => (aux_sym_360.aux_sym_353 (φ := aux_sym_4184 M) (.inr (.inl (c, i)))).aux_sym_828 (w i)).congr fun v aux_sym_6589 => by
      rw [aux_sym_10896 c 1 (by norm_num) v aux_sym_6589, aux_sym_9913, funext (sum_eq_lem_410 w v), (aux_lem_10128 aux_sym_7527 M c).aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) _ _ (aux_lem_2794 aux_sym_7527 M v),
        Finset.sum_div]
      simp only [aux_sym_4184, mul_div_assoc]
  have K : ∀ c, ∃ z : (aux_sym_6119 g M × aux_sym_6119 g M × aux_sym_6119 g M) × (Fin 4 → aux_sym_6119 g M) → ℂ, ∀ v ∈ aux_sym_6687 g,
      let G := fun (d : _ × (Fin 4 → aux_sym_6119 g M)) k => aux_sym_297 (aux_sym_7117 M (aux_sym_3296 M (d.2 0)) w v) (aux_sym_7117 M (aux_sym_3296 M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → aux_sym_6119 g M)) k => aux_sym_297 (aux_sym_7117 M (aux_sym_3296 M (d.2 2)) w v) (aux_sym_7117 M (aux_sym_3296 M (d.2 3)) w v) k 0
      let r := aux_sym_4184 M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := aux_decl_324 aux_sym_7527 aux_sym_1193 aux_sym_8610 hM c
    refine ⟨z, fun v aux_sym_6589 => ?_⟩
    have hH := aux_mem_lem_1557 aux_sym_7527 aux_sym_6589
    have h0 : aux_sym_8380 M v ≠ 0 := aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0
    have h1 := aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 fun i => c i
    have ch : ∀ {μ}, AuxNs1027 μ → AuxStruct76 (aux_sym_7117 M μ w v) 4 := fun f => AuxStruct76.aux_decl_181 _ _ fun k x => f.gen _ k v hH x
    have aux_sym_10075 := fun c => ch (aux_lem_10128 aux_sym_7527 M c)
    obtain ⟨aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := aux_sym_110 z (aux_sym_4578 M 0 (fun i => c i) 1 v / aux_sym_8380 M v) (aux_sym_10075 c) (ch (aux_lem_19156 aux_sym_7527 hM 0 0))
      (fun d => (aux_sym_10075 (d.2 0)).aux_sym_297 (aux_sym_10075 (d.2 1))) (fun d => (aux_sym_10075 (d.2 2)).aux_sym_297 (aux_sym_10075 (d.2 3)))
      (by rw [eq_of_complex_lem_27 aux_sym_7527 (aux_lem_19156 aux_sym_7527 hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [eq_of_complex_lem_27 aux_sym_7527 (aux_lem_19156 aux_sym_7527 hM 0 0) w hH 2 (by norm_num), aux_eq_zero_lem_581 aux_sym_7527 aux_sym_4847 hM w aux_sym_6589, zero_div]) fun s t => by
        have q := hz v hH (s • (aux_sym_5487 M v)⁻¹ *ᵥ w) (t • (aux_sym_5487 M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-aux_decl_129 M w v * s ^ 2 / 2) * exp (-aux_decl_129 M w v * t ^ 2 / 2) =
            exp (-aux_decl_129 M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-aux_decl_129 M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, aux_sym_7117 M μ w v 0 x = exp (-aux_decl_129 M w v * x ^ 2 / 2) * μ (aux_sym_3994 (x • (aux_sym_5487 M v)⁻¹ *ᵥ w)) v / aux_sym_8380 M v :=
          fun μ x => by simp only [aux_sym_7117, aux_decl_181, pow_zero, one_mul]; rfl
        simp only [aux_sym_297, e0]
        calc _ = exp (-aux_decl_129 M w v * s ^ 2 / 2) * exp (-aux_decl_129 M w v * t ^ 2 / 2) / aux_sym_8380 M v ^ 4 * (_ * _ * _ * aux_sym_8380 M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (aux_sym_4578 M 0 (fun i => c i) 1 v / aux_sym_8380 M v) = y → x = y * aux_sym_4184 M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [aux_sym_4184, aux_sym_2758, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ aux_sym_5555, r _ _ (aux_sym_3657.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (aux_sym_9236.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, aux_sym_360 (aux_sym_4184 M) 5 (a c 2) := fun c =>
    ((aux_sym_360.aux_sym_39 _ fun d => ((g1 _ _).mul (g1 _ _)).aux_sym_828 (z c d)).mul (aux_sym_360.aux_sym_353 _)).congr fun v aux_sym_6589 => (hz c v aux_sym_6589).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).aux_sym_828 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, aux_sym_360 (aux_sym_4184 M) 9 (a c 3) := fun c =>
    ((aux_sym_360.aux_sym_39 _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).aux_sym_828 _).aux_sym_828 (z c d)).mul (aux_sym_360.aux_sym_353 _)).congr
      fun v aux_sym_6589 => (hz c v aux_sym_6589).2.1
  have aux_sym_8244 := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).aux_sym_828 3).mono).add
    (((a1 c).mul (a2 d)).aux_sym_828 3).mono).add ((a0 c).mul (a3 d))
  have aux_sym_6438 : aux_sym_360 (aux_sym_4184 M) 13 (a c 4) :=
    ((aux_sym_360.aux_sym_39 _ fun d => (((((aux_sym_8244 _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).aux_sym_828 2)).add
      ((g1 _ _).mul (aux_sym_8244 _ _))).aux_sym_828 _).aux_sym_828 (z c d)).mul (aux_sym_360.aux_sym_353 _)).congr fun v aux_sym_6589 => (hz c v aux_sym_6589).2.2
  refine aux_sym_360.congr ?_ fun v aux_sym_6589 => (aux_sym_10896 c k hk v aux_sym_6589).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, aux_sym_6438.mono]

theorem aux_lem_32560 : auxDef_13557 := by
  intro aux_sym_7527 aux_sym_1193 aux_sym_8610 aux_sym_4847 g M hM c i j k l
  have aux_sym_5331 : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → aux_sym_2711 g) (F : complexDef_360 g → aux_sym_2711 g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * aux_sym_9913 M (w r) v m u) → aux_sym_360 (aux_sym_4184 M) 90 fun v => aux_sym_3296 M c (F v) v / aux_sym_8380 M v :=
    fun n m z w F hm e => (aux_sym_360.aux_sym_39 Finset.univ fun r => (aux_lem_16585 aux_sym_7527 aux_sym_1193 aux_sym_8610 aux_sym_4847 hM (w r) c m hm).aux_sym_828 (z r)).congr fun v aux_sym_6589 => by
      rw [funext (e v), (aux_lem_10128 aux_sym_7527 M c).aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) _ _ fun r => aux_lem_21116 aux_sym_7527 (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → aux_sym_2711 g := fun i => Pi.single i 1
  have aux_sym_2778 : ∀ v i u, u ⬝ᵥ (aux_sym_5487 M v)⁻¹ *ᵥ e i = aux_sym_10534 M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, aux_sym_10534]
  have h1 : ∀ v i j, e i ⬝ᵥ aux_sym_260 M v *ᵥ e j = aux_sym_260 M v i j := fun v i j => by simp [e]
  refine ⟨aux_sym_5331 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    aux_sym_5331 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    aux_sym_5331 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, aux_sym_9913, aux_sym_9856, aux_decl_129, aux_sym_2416, aux_sym_9490, aux_sym_4648, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, aux_sym_2778, h1, aux_eq_lem_11870 M v i j, aux_eq_lem_11870 M v i k,
      aux_eq_lem_11870 M v i l, aux_eq_lem_11870 M v j k, aux_eq_lem_11870 M v j l, aux_eq_lem_11870 M v k l]
    ring

end aux_sym_3620.P
