module
public import Proofs.MvPolynomial.MvpolyMatrixFinrank

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

theorem aux_lem_20642 : auxDef_3264 := by
  intro h_step_39849 hprime h_step_30039 h_step_16246 aux_sym_8683 hgen _ M hM h_step_21241 K _ A σ Ω h_step_54887 h_step_20539 L _ _ _ j i y h_step_13935 hy
    h_step_30331
  obtain ⟨U, t, u, N, aux_sym_4200, aux_sym_6395, aux_sym_5181⟩ := h_step_20539
  haveI : (mvpolyMatrixIdealDef_10 L i Ω M).IsPrime := hprime A.dim M L i Ω h_step_54887
  obtain ⟨h_step_32359, -, hindep⟩ := h_step_16246 K A σ U t u N M hM aux_sym_4200 aux_sym_6395
  have h_step_7256 : X (aux_sym_5276 hM) ∉ mvpolyMatrixIdealDef_10 L i Ω M := h_step_30039 A.dim M hM L i Ω h_step_54887
  have h_step_54353 : mvpolyIdealAlgHomDef_15 M L i Ω (X (aux_sym_5276 hM)) ≠ 0 := fun h0 =>
    h_step_7256 (by rw [← ring_hom_eq_lem_97]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, AuxNs6384 M A i Ω (A.aux_sym_7692 u N M)
      (mvpolyIdealAlgHomDef_15 M L i Ω (X c) / mvpolyIdealAlgHomDef_15 M L i Ω (X (aux_sym_5276 hM))) := fun c =>
    of_complex_sum_lem_3 h_step_39849 h_step_54887 hM h_step_7256
      (aux_sym_8683 M hM h_step_21241 K A σ Ω U t u N h_step_54887 ⟨aux_sym_4200, aux_sym_6395, aux_sym_5181⟩ L j i y h_step_13935 hy h_step_30331 c)
  have h_step_32821 : ∀ P : MvPolynomial (aux_sym_10374 A.dim M) L,
      aeval (fun c => mvpolyIdealAlgHomDef_15 M L i Ω (X c) /
        mvpolyIdealAlgHomDef_15 M L i Ω (X (aux_sym_5276 hM))) P ∈
        intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.auxDef_212, ∃ x ∈ intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω),
      AuxNs3987 M A i Ω (A.aux_sym_7692 u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨aux_sym_5737, -, h_step_30850, h_step_35591, h_step_24136⟩ := ne_zero_of_mvpoly_complex_lem_3 (A := A) h_step_39849 h_step_54887 h_step_7256
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, h_step_42650, hV, aux_sym_8036, hf, hPQ⟩ :=
      hgen M hM h_step_21241 K A σ Ω U t u N h_step_54887 ⟨aux_sym_4200, aux_sym_6395, aux_sym_5181⟩ f aux_sym_5737 h_step_30850 h_step_35591
    obtain ⟨m, w, aux_sym_1158, h_step_32476, hw, h_step_48230, h_step_49126, h_step_47041, h_step_4264⟩ := mvpoly_lin_indep_eq_of_ring_hom_lem i P Q hP hQ
    let ρ := mvpolyIdealAlgHomDef_15 M L i Ω
    let zc := aux_sym_5276 (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := mvpolyMatrixRingHomDef_5 i Ω M (X zc ^ e)
    have hD : ∀ z, mvpolyMatrixRingHomDef_5 i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = mvpolyMatrixRingHomDef_5 i Ω M (X zc) z ^ e := by simp [D, mvpolyMatrixRingHomDef_5]
      rw [this]
      exact pow_ne_zero _ hz
    have h_step_29212 : ∀ (R : MvPolynomial (aux_sym_10374 A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', mvpolyMatrixRingHomDef_5 i Ω M (X zc) z ≠ 0) → AuxNs6841 M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => mvpolyMatrixRingHomDef_5 i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let aux_sym_5721 : Fin (m + m) → mvpolyLocalizationDef_5 M L i Ω :=
      Fin.append (fun j => ρ (aux_sym_1158 j) / ρ (X zc) ^ e) (fun j => ρ (h_step_32476 j) / ρ (X zc) ^ e)
    have h_step_9918 : ∀ q, AuxNs6384 M A i Ω (A.aux_sym_7692 u N M) (aux_sym_5721 q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [aux_sym_5721, Fin.append_left]
        rw [aeval_eq_of_mvpoly_alg_hom_lem_12 ρ h_step_54353 (h_step_48230 j)]
        exact aeval_of_mvpoly_lem_59 hrep _
      | right j =>
        simp only [aux_sym_5721, Fin.append_right]
        rw [aeval_eq_of_mvpoly_alg_hom_lem_12 ρ h_step_54353 (h_step_49126 j)]
        exact aeval_of_mvpoly_lem_59 hrep _
    obtain ⟨n, a, aux_sym_5926, hrv⟩ := aux_lem_14796 _ aux_sym_5721 h_step_9918
    have h_step_49800 : ∀ j, aux_sym_5721 (Fin.castAdd m j) = ρ (aux_sym_1158 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have h_step_49566 : ∀ j, aux_sym_5721 (Fin.natAdd m j) = ρ (h_step_32476 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let aux_sym_1749 := Module.finBasis K L
    let d := Module.finrank K L
    let aux_sym_3303 : Fin m → Fin d → A.auxDef_212 := fun j l =>
      ∑ k, algebraMap K A.auxDef_212 (aux_sym_1749.repr (a (Fin.natAdd m j) k) l) * (f * aux_sym_5926 k) +
        ∑ k, algebraMap K A.auxDef_212 (aux_sym_1749.repr (-a (Fin.castAdd m j) k) l) * aux_sym_5926 k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (aux_sym_1749.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (aux_sym_1749.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have h_step_5022 : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.AuxNs5367 (A.aux_sym_7692 u N M) f hf' V' →
        (∀ k, A.AuxNs5367 (A.aux_sym_7692 u N M) (aux_sym_5926 k) (hh k) V') →
        ∀ j l, A.AuxNs5367 (A.aux_sym_7692 u N M) (aux_sym_3303 j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv h_step_29782 j l
      exact ((A.sum_of_complex_lem_33 (A.aux_sym_7692 u N M) _ (fun k => f * aux_sym_5926 k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (h_step_29782 k)).add A _
        (A.sum_of_complex_lem_33 (A.aux_sym_7692 u N M) _ aux_sym_5926 hh h_step_29782)).congr A _ fun z _ => rfl
    have h_step_44473 : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (aux_sym_1749 l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [sum_eq_of_ring_hom_alg_hom_lem_2 aux_sym_1749 σ i h_step_13935, sum_eq_of_ring_hom_alg_hom_lem_2 aux_sym_1749 σ i h_step_13935 (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have aux_sym_6647 : ∀ j l, aux_sym_3303 j l = 0 := by
      obtain ⟨aux_sym_9435, h_step_49792, hV1, hne1, hh, h_step_29782, h_step_15177⟩ := hrv V hV aux_sym_8036
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have aux_sym_8385 : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (aux_sym_1749 (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← h_step_13935, RingHom.comp_apply]
        have := (linearIndependent_smul aux_sym_1749.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ aux_sym_9435, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          mvpolyMatrixRingHomDef_5 i Ω M (aux_sym_1158 j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z / D z := by
        intro j z hz
        have h1 := h_step_15177 (Fin.castAdd m j)
        have h2 := h_step_15177 (Fin.natAdd m j)
        rw [h_step_49800] at h1
        rw [h_step_49566] at h2
        exact ⟨h1.aux_eq_lem_68 (h_step_29212 _ _ fun z hz => h_step_24136 z (h_step_42650 (h_step_49792 hz))) z hz,
          h2.aux_eq_lem_68 (h_step_29212 _ _ fun z hz => h_step_24136 z (h_step_42650 (h_step_49792 hz))) z hz⟩
      have aux_sym_3246 := hindep _ (fun q => i (aux_sym_1749 (e'.symm q).1) * w (e'.symm q).2)
        (fun q => aux_sym_3303 (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        aux_sym_9435 hV1 hne1 aux_sym_8385 (fun q => h_step_5022 aux_sym_9435 h hh (hf.mono A _ h_step_49792) h_step_29782 _ _) (fun z hz => by
          obtain ⟨hQz, h_step_46627⟩ := hPQ z (h_step_49792 hz)
          have hDz := hD z (h_step_24136 z (h_step_42650 (h_step_49792 hz)))
          rw [show (∑ q, i (aux_sym_1749 (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (aux_sym_1749 p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (aux_sym_1749 p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (aux_sym_1749 l) * w j * G h hh j l z =
              w j * (h z * (mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z / D z) - mvpolyMatrixRingHomDef_5 i Ω M (aux_sym_1158 j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← h_step_44473 h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => aux_sym_3667 M Ω z c) P =
              ∑ j, w j * mvpolyMatrixRingHomDef_5 i Ω M (aux_sym_1158 j) z := h_step_47041 _
          have h_step_42283 : eval (fun c => aux_sym_3667 M Ω z c) Q =
              ∑ j, w j * mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z := h_step_4264 _
          have key : h z * eval (fun c => aux_sym_3667 M Ω z c) Q -
              eval (fun c => aux_sym_3667 M Ω z c) P = 0 := by
            rw [h_step_46627, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, h_step_42283] at key
          have : ∑ j, w j * (h z * (mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z / D z) -
              mvpolyMatrixRingHomDef_5 i Ω M (aux_sym_1158 j) z / D z) =
              (h z * ∑ j, w j * mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z -
                ∑ j, w j * mvpolyMatrixRingHomDef_5 i Ω M (aux_sym_1158 j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using aux_sym_3246 (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := aux_sym_8036
    have h_step_40760 : ∑ j, w j * mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z₁ ≠ 0 := by
      have : eval (fun c => aux_sym_3667 M Ω z₁ c) Q =
          ∑ j, w j * mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j) z₁ := h_step_4264 _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, aux_sym_1391⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_40760
    have h_step_37466 : mvpolyMatrixRingHomDef_5 i Ω M (h_step_32476 j₀) z₁ ≠ 0 := right_ne_zero_of_mul aux_sym_1391
    have h_step_24317 : h_step_32476 j₀ ∉ mvpolyMatrixIdealDef_10 L i Ω M := fun hmem =>
      h_step_37466 ((eval_iff_of_mvpoly_lem_6 i Ω _).1 hmem z₁)
    refine ⟨ρ (aux_sym_1158 j₀) / ρ (h_step_32476 j₀), ?_, ?_⟩
    · have aux_sym_5406 : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ h_step_54353
      rw [← div_div_div_cancel_right₀ aux_sym_5406, aeval_eq_of_mvpoly_alg_hom_lem_12 ρ h_step_54353 (h_step_48230 j₀),
        aeval_eq_of_mvpoly_alg_hom_lem_12 ρ h_step_54353 (h_step_49126 j₀)]
      exact div_mem (h_step_32821 _) (h_step_32821 _)
    · intro V₀ h_step_47763 h_step_43780
      obtain ⟨aux_sym_4170, h_step_10101, aux_sym_6200, h_step_29802, h_step_14261⟩ :=
        ne_zero_of_mvpoly_complex_lem_3 (A := A) h_step_39849 h_step_54887 h_step_24317 h_step_47763 h_step_43780
      obtain ⟨aux_sym_10278, h_step_46982, aux_sym_4620, h_step_18427, h_step_53859⟩ :=
        ne_zero_of_mvpoly_complex_lem_3 (A := A) h_step_39849 h_step_54887 h_step_7256 aux_sym_6200 h_step_29802
      obtain ⟨aux_sym_5670, h_step_13553, hV2, hne2, hh, h_step_29782, h_step_15177⟩ := hrv aux_sym_10278 aux_sym_4620 h_step_18427
      obtain ⟨hf', aux_sym_1518, h_step_30902, hV3, h_step_19760, -, hfv⟩ := h_step_32359 f aux_sym_5670 hV2 hne2
      refine ⟨aux_sym_1518, h_step_30902.trans (h_step_13553.trans (h_step_46982.trans h_step_10101)), hV3, h_step_19760, hf', hfv, aux_sym_1158 j₀,
        h_step_32476 j₀, rfl, fun z hz => ⟨h_step_14261 z (h_step_46982 (h_step_13553 (h_step_30902 hz))), ?_⟩⟩
      have h_step_54337 : ∀ z ∈ aux_sym_1518, mvpolyMatrixRingHomDef_5 i Ω M (X zc) z ≠ 0 := fun z hz => h_step_53859 z (h_step_13553 (h_step_30902 hz))
      have h_step_48438 : ∀ k, A.AuxNs5367 (A.aux_sym_7692 u N M) (aux_sym_5926 k) (hh k) aux_sym_1518 := fun k =>
        (h_step_29782 k).mono A _ h_step_30902
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have aux_sym_6589 := h_step_5022 aux_sym_1518 hf' hh hfv h_step_48438 j₀ l
        rw [aux_sym_6647 j₀ l] at aux_sym_6589
        have h_step_21419 : A.AuxNs5367 (A.aux_sym_7692 u N M) (0 : A.auxDef_212) (fun _ => 0) aux_sym_1518 := by
          simpa using A.alg_hom_of_complex_lem (A.aux_sym_7692 u N M) (0 : K) aux_sym_1518
        exact aux_sym_6589.aux_lem_392 A _ h_step_21419 z hz
      have h_step_1239 := h_step_44473 hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at h_step_1239
      have h1 := h_step_15177 (Fin.castAdd m j₀)
      have h2 := h_step_15177 (Fin.natAdd m j₀)
      rw [h_step_49800] at h1
      rw [h_step_49566] at h2
      have e1 := (h1.mono h_step_30902).aux_eq_lem_68 (h_step_29212 _ _ h_step_54337) z hz
      have e2 := (h2.mono h_step_30902).aux_eq_lem_68 (h_step_29212 _ _ h_step_54337) z hz
      rw [e1, e2] at h_step_1239
      have hDz := hD z (h_step_54337 z hz)
      have hQz := h_step_14261 z (h_step_46982 (h_step_13553 (h_step_30902 hz)))
      rw [eq_div_iff hQz]
      field_simp at h_step_1239
      linear_combination -h_step_1239
  choose φ₀ h_step_39044 hφ using hex
  have h_step_29361 : ∀ f x, AuxNs3987 M A i Ω (A.aux_sym_7692 u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq h_step_39849 h_step_54887 hx
  have h_step_26425 : ∀ k : K, AuxNs3987 M A i Ω (A.aux_sym_7692 u N M)
      (algebraMap K A.auxDef_212 k) (algebraMap L _ (algebraMap K L k)) :=
    alg_hom_lem_78 h_step_13935
  let φ : A.auxDef_212 →+* intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, h_step_39044 f⟩
      map_one' := Subtype.ext (h_step_29361 1 1 (by simpa using h_step_26425 1))
      map_mul' := fun f f' => Subtype.ext (h_step_29361 _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (h_step_29361 0 0 (by simpa using h_step_26425 0))
      map_add' := fun f f' => Subtype.ext (h_step_29361 _ _ ((hφ f).add (hφ f'))) }
  have h_step_5731 : ∀ f, ((φ f : intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω)) :
      mvpolyLocalizationDef_5 M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨mvpolyLocalizationDef_5 M L i Ω, inferInstance, inferInstance, mvpolyIdealAlgHomDef_15 M L i Ω, φ,
    aux_lem_32904 M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (h_step_29361 _ _ (h_step_26425 k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let aux_sym_1749 := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply lin_indep_of_sum_lem_2
    intro g hg
    obtain ⟨V, -, hV, aux_sym_8036, h, hh⟩ := AuxNs3987.aux_lem_6477 n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have aux_sym_6647 : ∑ k, algebraMap L (mvpolyLocalizationDef_5 M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have h_step_27226 := alg_hom_sum_of_complex_lem aux_sym_8036 g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [aux_sym_6647] at h_step_27226
    have h_step_18726 : AuxNs6841 M i Ω (0 : mvpolyLocalizationDef_5 M L i Ω) (fun _ => 0) V := by
      simpa using alg_hom_of_complex_lem_2 M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := h_step_27226.aux_eq_lem_68 h_step_18726
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => aux_sym_1749.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (aux_sym_1749 l) := by
      intro k
      conv_lhs => rw [← aux_sym_1749.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← h_step_13935]
      rfl
    have aux_sym_8385 : (letI := σ.toAlgebra; LinearIndependent K fun l => i (aux_sym_1749 l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← h_step_13935, RingHom.comp_apply] }
      exact aux_sym_1749.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have aux_sym_3246 := hindep _ (fun l => i (aux_sym_1749 l))
      (fun l => ∑ k, algebraMap K A.auxDef_212 (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV aux_sym_8036 aux_sym_8385
      (fun l => A.sum_of_complex_lem_33 (A.aux_sym_7692 u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using aux_sym_3246 l)
    intro k
    exact aux_sym_1749.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (mvpolyLocalizationDef_5 M L i Ω) :=
      S.map (intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω)).val.toRingHom
    have h_step_38552 : ∀ a : L, algebraMap L (mvpolyLocalizationDef_5 M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have h_step_21882 : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), h_step_5731 f⟩
    have h_step_28292 : ∀ c, mvpolyIdealAlgHomDef_15 M L i Ω (X c) /
        mvpolyIdealAlgHomDef_15 M L i Ω (X (aux_sym_5276 hM)) ∈ S' := by
      intro c
      obtain ⟨aux_sym_5737, -, h_step_30850, h_step_35591, h_step_24136⟩ := ne_zero_of_mvpoly_complex_lem_3 (A := A) h_step_39849 h_step_54887 h_step_7256
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, aux_sym_9871⟩ := aux_sym_8683 M hM h_step_21241 K A σ Ω U t u N h_step_54887
        ⟨aux_sym_4200, aux_sym_6395, aux_sym_5181⟩ L j i y h_step_13935 hy h_step_30331 c
      obtain ⟨h, V, h_step_42650, hV, aux_sym_8036, hf, hrel⟩ := aux_sym_9871 aux_sym_5737 h_step_30850 h_step_35591
      obtain ⟨V', h_step_29783, hV', hne', h', hh'⟩ := AuxNs3987.aux_lem_6477 n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV aux_sym_8036
      have hsum := alg_hom_sum_of_complex_lem hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have h_step_32952 : AuxNs6841 M i Ω
          (mvpolyIdealAlgHomDef_15 M L i Ω (X c) / mvpolyIdealAlgHomDef_15 M L i Ω (X (aux_sym_5276 hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (aux_sym_5276 hM), rfl, fun z hz => ⟨h_step_24136 z (h_step_42650 (h_step_29783 hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.aux_lem_392 A _ ((hf k).mono A _ h_step_29783) z hz
        simp only [e1, mvpoly_eq_of_complex_lem_14]
        rw [← hrel z (h_step_29783 hz)]
        rfl
      rw [← hsum.eq h_step_39849 h_step_54887 hV' hne' h_step_32952]
      exact sum_mem fun k _ => mul_mem (h_step_38552 _) (h_step_21882 _)
    let I' := S'.toIntermediateField h_step_38552
    have hle : intermediateFieldMvpolyAlgHomDef_5 hM (mvpolyIdealAlgHomDef_15 M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact h_step_28292 c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : mvpolyLocalizationDef_5 M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end aux_sym_5167.aux_sym_6953
