module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly37
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly42

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial AuxNs1303 IntermediateFieldMvpolyNs28

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem mem_of_mvpoly_lem_56 {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.mvpolyFinsetDef_9) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem alg_hom_eq_lem_223 (Dc : aux_sym_10522 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.aux_sym_296 t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.aux_sym_1161 t y v := by
  funext v
  rcases v with a | j <;> simp [aux_sym_10522.aux_sym_296, Cone.aux_sym_4097, Cone.aux_sym_1161]

omit [NumberField L] [NumberField L'] in
theorem alg_hom_eq_lem_403 (D aux_sym_6401 : aux_sym_10522 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    aux_sym_6401.aux_sym_296 t y v = algebraMap L L' (aux_sym_6401.s / D.s) ^ 𝒞.aux_sym_257 v * D.aux_sym_296 t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [aux_sym_10522.aux_sym_296, Cone.aux_sym_4097, Cone.aux_sym_257, div_pow] <;>
    field_simp

theorem aeval_ne_zero_lem_30 {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : AuxNs1303 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : aux_sym_10522 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem alg_hom_eq_lem_340 (hd : Dc.AuxNs566 d₀ _ c t y ζ) :
    polyRingHomAevalDef_2 ζ Dc.aux_sym_6362 (polyDef_29 c) = algebraMap L L' Dc.aux_sym_5344 :=
  aux_eq_lem_7545 ζ _ _ _ _ _ (fun k => by
    rw [aux_eq_lem_5772, aux_eq_lem_9762 ζ (c := c) (l := auxDef_2507 c k)
      (by simp [aux_sym_8554, auxDef_2507])]) hd.2.2.2.1

theorem aux_eq_lem_7724 (hd : Dc.AuxNs566 d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    polyRingHomAevalDef_2 ζ Dc.aux_sym_6362 (auxDef_9411 c v) = Dc.aux_sym_296 t y v := by
  rcases v with a | j
  · exact alg_hom_eq_lem_164 ζ c _ _ _ _ _ _ (alg_hom_eq_lem_340 ζ c Dc hd) (fun k => by
      rw [aux_eq_lem_5772, aux_eq_lem_9762 ζ (c := c) (l := auxDef_8474 c a k)
        (by simp [aux_sym_8554, auxDef_8474])]) (hd.2.2.2.2.1 a)
  · exact aux_eq_lem_7545 ζ _ _ _ _ _ (fun k => by
      rw [aux_eq_lem_5772, aux_eq_lem_9762 ζ (c := c) (l := auxDef_10725 c j k)
        (by simp [aux_sym_8554, auxDef_10725])]) (hd.2.2.2.2.2.1 j)

theorem aux_eq_lem_3680 (hd : Dc.AuxNs566 d₀ _ c t y ζ) :
    polyRingHomAevalDef_2 ζ Dc.aux_sym_6362 (polyDef_33 c) = Dc.G :=
  aux_eq_lem_7545 ζ _ _ _ _ _ (fun k => by
    rw [aux_eq_lem_5772, aux_eq_lem_9762 ζ (c := c) (l := auxDef_10509 c k)
      (by simp [aux_sym_8554, auxDef_10509])]) hd.2.2.2.2.2.2.1

theorem aux_eq_lem_11578 (hd : Dc.AuxNs566 d₀ _ c t y ζ) (f : 𝒞.Φ) :
    polyRingHomAevalDef_2 ζ Dc.aux_sym_6362 (polyDef_56 c f) = Dc.A f :=
  aux_eq_lem_7545 ζ _ _ _ _ _ (fun k => by
    rw [aux_eq_lem_5772, aux_eq_lem_9762 ζ (c := c) (l := auxDef_10446 c f k)
      (by simp [aux_sym_8554, auxDef_10446])]) (hd.2.2.2.2.2.2.2 f)

theorem eq_zero_of_poly_finrank_lem (θ : L')
    (aux_sym_2099 : minpoly ℚ θ = polySumDef_6 _ (ζ (den c)) (fun k => ζ (auxDef_8348 c k)))
    (h : Polynomial (mvpolyDef_152 𝒞 d₀ (Module.finrank ℚ L'))) (hh : polyRingHomAevalDef_2 ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : auxDef_4861 ζ (polyDef_49 c h k) = 0 := by
  rw [polyDef_49, eq_of_poly_ring_hom_lem_31 _ (poly_lem_93 c), aux_eq_lem_4073 ζ c θ aux_sym_2099]
  exact eq_zero_of_poly_aeval_lem _ _ hh _

theorem finrank_norm_of_intermediate_field_lem (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (aux_sym_2099 : minpoly ℚ θ = polySumDef_6 _ (ζ (den c)) (fun k => ζ (auxDef_8348 c k)))
    (h : Polynomial (mvpolyDef_152 𝒞 d₀ (Module.finrank ℚ L'))) :
    auxDef_4861 ζ (aux_sym_9797 (polySumDef_4 c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (polyRingHomAevalDef_2 ζ θ h) := by
  rw [eq_of_poly_ring_hom_lem_37 _ (poly_lem_93 c), aux_eq_lem_4073 ζ c θ aux_sym_2099, finrank_norm_eq_of_intermediate_field_lem_3 hθ]
  rfl

theorem poly_alg_hom_lem_24 (hd : Dc.AuxNs566 d₀ _ c t y ζ) :
    polyRingHomAevalDef_2 ζ Dc.aux_sym_6362 ((Polynomial.derivative (polySumDef_16 c)).comp (polyDef_29 c)) =
      algebraMap L L' (Polynomial.aeval Dc.aux_sym_5344 (Polynomial.derivative (minpoly ℚ Dc.aux_sym_5344))) := by
  rw [poly_aeval_eq_lem_34, alg_hom_eq_lem_340 ζ c Dc hd, ← Polynomial.derivative_map,
    aux_eq_lem_8629 ζ c Dc.aux_sym_5344 hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem eq_zero_of_finrank_aeval_lem (g : ℕ) (aux_sym_6589 : Dc.intermediateFieldAevalSumDef g t y) (hd : Dc.AuxNs566 d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0)
    (i : auxDef_29 𝒞 (Module.finrank ℚ L')) :
    auxDef_4861 ζ (aevalSumDef g c i) = 0 := by
  have aux_sym_2202 := aux_eq_lem_7724 ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine eq_zero_of_poly_finrank_lem ζ c Dc.aux_sym_6362 hd.2.1 _ ?_ k
    rw [poly_aeval_eq_lem_34, alg_hom_eq_lem_340 ζ c Dc hd, aux_eq_lem_8629 ζ c Dc.aux_sym_5344 hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine eq_zero_of_poly_finrank_lem ζ c Dc.aux_sym_6362 hd.2.1 _ ?_ k
    rw [aeval_eq_of_mvpoly_poly_lem]
    simp only [aux_sym_2202]
    rw [alg_hom_eq_lem_223]
    exact aeval_eq_zero_of_mvpoly_ideal_lem_4 _ _ _ 𝒞.I 𝒞.aux_sym_6678 hI G.1 (mem_of_mvpoly_lem_56 G.2)
  · refine eq_zero_of_poly_finrank_lem ζ c Dc.aux_sym_6362 hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, aeval_eq_of_mvpoly_poly_lem, aux_sym_2202,
      aux_eq_lem_3680 ζ c Dc hd, aux_eq_lem_11578 ζ c Dc hd]
    rw [aux_sym_6589.2.2.2.2, sub_self]

theorem aux_eq_lem_10213 (g a : ℕ) (aux_sym_6589 : Dc.intermediateFieldAevalSumDef g t y) (hd : Dc.AuxNs566 d₀ _ c t y ζ) :
    auxDef_4861 ζ (polyDef_207 g a c) = Dc.polyAlgHomNormDef_2 g a := by
  rw [polyDef_207, finrank_norm_of_intermediate_field_lem ζ c Dc.aux_sym_6362 aux_sym_6589.1 hd.2.1, aux_sym_10522.polyAlgHomNormDef_2, map_pow,
    map_pow, map_mul, poly_alg_hom_lem_24 ζ c Dc hd, aux_eq_lem_3680 ζ c Dc hd]

theorem poly_finrank_ne_zero_lem (g : ℕ) (aux_sym_6589 : Dc.intermediateFieldAevalSumDef g t y) (hd : Dc.AuxNs566 d₀ _ c t y ζ) :
    auxDef_4861 ζ (aux_sym_9797 (polySumDef_4 c) (Module.finrank ℚ L')
      (Polynomial.derivative (polySumDef_4 c))) ≠ 0 ∧
    auxDef_4861 ζ (aux_sym_9797 (polySumDef_4 c) (Module.finrank ℚ L')
      ((Polynomial.derivative (polySumDef_16 c)).comp (polyDef_29 c))) ≠ 0 ∧
    auxDef_4861 ζ (aux_sym_9797 (polySumDef_4 c) (Module.finrank ℚ L') (polyDef_33 c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [finrank_norm_of_intermediate_field_lem ζ c Dc.aux_sym_6362 aux_sym_6589.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [poly_aeval_eq_lem_28, ← Polynomial.derivative_map, aux_eq_lem_4073 ζ c Dc.aux_sym_6362 hd.2.1]
    exact aeval_ne_zero_lem_30 _
  · rw [poly_alg_hom_lem_24 ζ c Dc hd]
    exact (map_ne_zero _).mpr (aeval_ne_zero_lem_30 _)
  · rw [aux_eq_lem_3680 ζ c Dc hd]
    exact aux_sym_6589.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : AuxNs1303 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D aux_sym_6401 : aux_sym_10522 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem aux_eq_lem_12817 (hx : auxDef_1908 d₀ _ D aux_sym_6401 ζ) :
    polyRingHomAevalDef_2 ζ D.aux_sym_6362 polyDef_11 = aux_sym_6401.aux_sym_6362 :=
  aux_eq_lem_7545 ζ _ _ _ _ _ (fun k => by
    rw [aux_eq_lem_5772, aux_eq_lem_16430 ζ (l := auxDef_627 k)
      (by simp [aux_sym_4458, auxDef_627])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem aux_eq_lem_8602 (hx : auxDef_1908 d₀ _ D aux_sym_6401 ζ) :
    polyRingHomAevalDef_2 ζ aux_sym_6401.aux_sym_6362 polyDef_184 = D.aux_sym_6362 :=
  aux_eq_lem_7545 ζ _ _ _ _ _ (fun k => by
    rw [aux_eq_lem_5772, aux_eq_lem_16430 ζ (l := auxDef_9399 k)
      (by simp [aux_sym_4458, auxDef_9399])]) hx.2.2.1

theorem alg_hom_eq_lem_84 (hd : D.AuxNs566 d₀ _ true t y ζ)
    (hx : auxDef_1908 d₀ _ D aux_sym_6401 ζ) :
    polyRingHomAevalDef_2 ζ D.aux_sym_6362 polyDef_82 = algebraMap L L' (aux_sym_6401.s / D.s) :=
  alg_hom_eq_lem_164 ζ true _ _ _ _ _ _ (alg_hom_eq_lem_340 ζ true D hd) (fun k => by
    rw [aux_eq_lem_5772, aux_eq_lem_16430 ζ (l := auxDef_10837 k)
      (by simp [aux_sym_4458, auxDef_10837])])
    hx.2.2.2

theorem alg_hom_norm_eq_lem_3 (g : ℕ) (aux_sym_6589 : D.intermediateFieldAevalSumDef g t y) (hd : D.AuxNs566 d₀ _ true t y ζ)
    (hx : auxDef_1908 d₀ _ D aux_sym_6401 ζ) :
    auxDef_4861 ζ auxDef_4775 = Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) := by
  rw [auxDef_4775, finrank_norm_of_intermediate_field_lem ζ true D.aux_sym_6362 aux_sym_6589.1 hd.2.1,
    alg_hom_eq_lem_84 ζ D aux_sym_6401 hd hx]

theorem eq_zero_of_finrank_lem_3 (g : ℕ) (aux_sym_6589 : D.intermediateFieldAevalSumDef g t y) (hd : D.AuxNs566 d₀ _ true t y ζ)
    (h_step_17771 : aux_sym_6401.AuxNs566 d₀ _ false t y ζ) (hx : auxDef_1908 d₀ _ D aux_sym_6401 ζ)
    (i : auxDef_2512 𝒞 (Module.finrank ℚ L')) : auxDef_4861 ζ (polyDef_206 i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine eq_zero_of_poly_finrank_lem ζ true D.aux_sym_6362 hd.2.1 _ ?_ k
    rw [poly_aeval_eq_lem_34, aux_eq_lem_12817 ζ D aux_sym_6401 hx, aux_eq_lem_4073 ζ false aux_sym_6401.aux_sym_6362 h_step_17771.2.1,
      minpoly.aeval]
  · refine eq_zero_of_poly_finrank_lem ζ true D.aux_sym_6362 hd.2.1 _ ?_ k
    rw [map_sub, poly_aeval_eq_lem_34, aux_eq_lem_12817 ζ D aux_sym_6401 hx, poly_eq_lem_95, ← poly_aeval_eq_lem_28,
      aux_eq_lem_8602 ζ D aux_sym_6401 hx, sub_self]
  · refine eq_zero_of_poly_finrank_lem ζ true D.aux_sym_6362 hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, poly_aeval_eq_lem_34, aux_eq_lem_12817 ζ D aux_sym_6401 hx,
      ← poly_aeval_eq_lem_28, aux_eq_lem_7724 ζ false aux_sym_6401 h_step_17771, alg_hom_eq_lem_84 ζ D aux_sym_6401 hd hx,
      aux_eq_lem_7724 ζ true D hd, alg_hom_eq_lem_403 D aux_sym_6401 t y aux_sym_6589.2.2.1, sub_self]

end Final

public theorem aux_lem_17935 : numberFieldFinrankFinsetDef_4 := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D aux_sym_6401 S ζ h_step_52168 hD h_step_48966 hd h_step_17771 hx h_step_12597
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := h_step_17771.1.ne'
  have h₃ : ζ auxDef_3142 ≠ 0 := hx.1.ne'
  have h_step_45022 : ∀ E, auxDef_4861 ζ E = 0 → eval ζ (auxDef_2382 E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := eval_ne_zero_lem_21 ζ h₁ h₂ h₃ E
    have : ((eval ζ (auxDef_2382 E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have h_step_37431 : ∀ E, auxDef_4861 ζ E ≠ 0 → eval ζ (auxDef_2382 E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := eval_ne_zero_lem_21 ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact h_step_45022 _ (eq_zero_of_finrank_aeval_lem ζ false aux_sym_6401 g h_step_48966 h_step_17771 h_step_52168.2.2.1 i)
      · exact h_step_45022 _ (eq_zero_of_finrank_aeval_lem ζ true D g hD hd h_step_52168.2.2.1 i)
    · exact h_step_45022 _ (eq_zero_of_finrank_lem_3 ζ D aux_sym_6401 g hD hd h_step_17771 hx i)
    · obtain ⟨hB, -, hX, -, hA, h_step_20222, -, -⟩ := h_step_12597
      fin_cases i
      · have hnum : auxDef_4861 ζ (auxDef_3161 g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.polyAlgHomNormDef_2 g a * Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) ^
              (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat := by
          simp only [auxDef_3161, map_mul, map_pow, aux_eq_lem_5772, aux_eq_lem_5986,
            aux_eq_lem_10213 ζ true D g a hD hd, alg_hom_norm_eq_lem_3 ζ D aux_sym_6401 g hD hd hx]
        have hden : auxDef_4861 ζ (auxDef_788 g e a a') = (ζ (den false) : ℚ) ^ a' *
            aux_sym_6401.polyAlgHomNormDef_2 g a * Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) ^
              (auxDef_7992 (𝒞 := 𝒞) g e a).toNat := by
          simp only [auxDef_788, map_mul, map_pow, aux_eq_lem_5772, aux_eq_lem_5986,
            aux_eq_lem_10213 ζ false aux_sym_6401 g a h_step_48966 h_step_17771, alg_hom_norm_eq_lem_3 ζ D aux_sym_6401 g hD hd hx]
        have h_step_31994 : auxDef_4861 ζ (auxDef_788 g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [aux_sym_10522.polyAlgHomNormDef_2]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (aeval_ne_zero_lem_30 _))
                h_step_48966.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero h_step_48966.2.2.1 hD.2.2.1
        have h_step_28292 : (ζ (aux_sym_195 0) : ℚ) / ζ (aux_sym_195 1) =
            auxDef_4861 ζ (auxDef_3161 g e a a') / auxDef_4861 ζ (auxDef_788 g e a a') := by
          rw [hX, hnum, hden, algHomNormDef]
        have hB' : (ζ (aux_sym_195 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' h_step_31994] at h_step_28292
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (auxDef_5003 g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [auxDef_5003, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [eval_lem_16 ζ h₁ h₂ h₃, eval_lem_16 ζ h₁ h₂ h₃,
            max_comm (mvpolyDef_199 (aux_sym_8554 true) (auxDef_3161 g e a a')),
            max_comm (mvpolyDef_199 (aux_sym_8554 false) (auxDef_3161 g e a a')),
            max_comm (mvpolyDef_199 aux_sym_4458 (auxDef_3161 g e a a'))]
          exact key _ _ _ _ _ h_step_28292
        exact_mod_cast this
      · change eval ζ (auxDef_5003 g e a a' 1) = 0
        simp only [auxDef_5003, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (auxDef_5003 g e a a' 2) = 0
        simp only [auxDef_5003, map_sub, map_add, map_mul, eval_X, map_one, h_step_20222, sub_self]
  · have hT := poly_finrank_ne_zero_lem ζ true D g hD hd
    have hF := poly_finrank_ne_zero_lem ζ false aux_sym_6401 g h_step_48966 h_step_17771
    have h_step_5195 : auxDef_4861 ζ (aux_sym_9797 (polySumDef_4 true) (Module.finrank ℚ L')
        (auxDef_9411 true (Sum.inl a₀))) ≠ 0 := by
      rw [finrank_norm_of_intermediate_field_lem ζ true D.aux_sym_6362 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        aux_eq_lem_7724 ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 h_step_52168.2.2.2.2.1)
    have hΔ : auxDef_4861 ζ (aux_sym_9797 (polySumDef_4 true) (Module.finrank ℚ L')
        (aeval (auxDef_9411 true) (𝒞.Δ α))) ≠ 0 := by
      rw [finrank_norm_of_intermediate_field_lem ζ true D.aux_sym_6362 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        aeval_eq_of_mvpoly_poly_lem]
      simp only [aux_eq_lem_7724 ζ true D hd]
      rw [alg_hom_eq_lem_223]
      obtain ⟨m, hm⟩ := 𝒞.fld_2181 α
      rw [aeval_eq_of_mvpoly_lem_183 _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) h_step_52168.2.2.2.1
    have hR : auxDef_4861 ζ auxDef_4775 ≠ 0 := by
      rw [alg_hom_norm_eq_lem_3 ζ D aux_sym_6401 g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero h_step_48966.2.2.1 hD.2.2.1
    simp only [polyAevalProdDef, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (h_step_37431 _ hT.1) (h_step_37431 _ hT.2.1)) (h_step_37431 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (h_step_37431 _ hF.1) (h_step_37431 _ hF.2.1)) (h_step_37431 _ hF.2.2))))
      (h_step_37431 _ h_step_5195)) (h_step_37431 _ hΔ)) (h_step_37431 _ hR)

end aux_sym_5167.aux_sym_6953
