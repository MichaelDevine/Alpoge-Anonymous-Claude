import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace ArtinGaloisNs922

open MvPolynomial

theorem poly_eq_of_mvpoly_lem_76 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X y : Ω)
    (H : MvPolynomial (Fin 2) K) :
    Polynomial.eval y (Polynomial.map (aeval fun _ : Fin 1 => X).toRingHom
      (finSuccEquiv K 1 H)) = aeval (Fin.cons y (fun _ => X) : Fin 2 → Ω) H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

theorem abs_eq_lem_320 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X : Ω)
    (hX : Transcendental K X) (H : MvPolynomial (Fin 2) K) (hH : H ≠ 0) :
    {y : Ω | aeval (Fin.cons y (fun _ => X) : Fin 2 → Ω) H = 0}.Finite := by
  have hc : Function.Injective (aeval fun _ : Fin 1 => X : MvPolynomial (Fin 1) K →ₐ[K] Ω) :=
    algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_unique_type_iff.mpr hX)
  have hP : Polynomial.map (aeval fun _ : Fin 1 => X).toRingHom (finSuccEquiv K 1 H) ≠ 0 := by
    intro h
    apply hH
    have h1 : finSuccEquiv K 1 H = 0 :=
      Polynomial.map_injective _ hc (h.trans (Polynomial.map_zero _).symm)
    exact (finSuccEquiv K 1).injective (h1.trans (map_zero _).symm)
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, poly_eq_of_mvpoly_lem_76] at hy ⊢
  exact hy

theorem abs_eq_zero_of_mvpoly_poly_lem_26 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X : Ω)
    (hX : Transcendental K X) (H : MvPolynomial (Fin 2) K) (hH : H ≠ 0) :
    {w : Fin 2 → Ω | w 1 = X ∧ aeval w H = 0}.Finite := by
  refine ((abs_eq_lem_320 X hX H hH).image fun y => (Fin.cons y (fun _ => X) : Fin 2 → Ω)).subset
    fun w hw => ⟨w 0, ?_, ?_⟩
  · have e : (Fin.cons (w 0) (fun _ => X) : Fin 2 → Ω) = w := by
      funext m
      fin_cases m
      · rfl
      · exact hw.1.symm
    simp only [Set.mem_ofPred_eq, e]
    exact hw.2
  · funext m
    fin_cases m
    · rfl
    · exact hw.1.symm

theorem mvpoly_poly_abs_exists_lem_2 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (X : Ω)
    (hX : Transcendental K X) (H : MvPolynomial (Fin 2) K) (hH : H ≠ 0) (j : Fin 2) :
    {w : Fin 2 → Ω | w j = X ∧ aeval w H = 0}.Finite := by
  fin_cases j
  · have h_lt_hyp_1960 : rename (Equiv.swap (0 : Fin 2) 1) H ≠ 0 := fun h =>
      hH (rename_injective _ (Equiv.injective _) (h.trans (map_zero _).symm))
    refine ((abs_eq_zero_of_mvpoly_poly_lem_26 X hX _ h_lt_hyp_1960).image fun v => v ∘ Equiv.swap (0 : Fin 2) 1).subset
      fun w hw => ⟨w ∘ Equiv.swap (0 : Fin 2) 1, ⟨?_, ?_⟩, ?_⟩
    · simpa using hw.1
    · rw [aeval_rename]
      have e : (w ∘ Equiv.swap (0 : Fin 2) 1) ∘ Equiv.swap (0 : Fin 2) 1 = w := by
        funext m
        simp
      rw [e]
      exact hw.2
    · funext m
      simp
  · exact abs_eq_zero_of_mvpoly_poly_lem_26 X hX H hH

theorem artin_galois_mem_lem_514 {E L Ω : Type} [Field E] [Field L] [Algebra E L] [Field Ω] (ψ : L →+* Ω)
    (S : Subfield Ω) (s : Set L) (hs : IntermediateField.adjoin E s = ⊤)
    (hE : ∀ e, ψ (algebraMap E L e) ∈ S) (hsS : ∀ x ∈ s, ψ x ∈ S) (x : L) : ψ x ∈ S := by
  let T : IntermediateField E L := (S.comap ψ).toIntermediateField hE
  have h : IntermediateField.adjoin E s ≤ T := IntermediateField.adjoin_le_iff.mpr hsS
  rw [hs] at h
  exact h IntermediateField.mem_top

end ArtinGaloisNs922

theorem ArtinGaloisNs922 : IsCoreArithmeticEqPred48 := by
  intro _ h_step_hyp_56208 h_step_hyp_17296 h_step_hyp_14894 A B E L _ _ _ _ _ _ _ g a t ρ n z G k h_step_hyp_57458 hT core_arithmetic_eq_lem_3266 h_step_hyp_20206 hP hk
  by_contra hna
  obtain ⟨σ, hσ, h_le_hyp_8620⟩ := h_step_hyp_17296 E k (t a) hna
  obtain ⟨j, hj⟩ := (h_step_hyp_56208 E L n z G).1 hP hT
  have hfd := (((h_step_hyp_56208 E L n z G).2 j hj).2 hP).1
  let K := AlgebraicClosure E
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  let Ω := AlgebraicClosure (RatFunc K)
  let X : Ω := algebraMap (RatFunc K) Ω RatFunc.X
  have hX : Transcendental K X :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) Ω).injective).mpr
      RatFunc.transcendental_X
  choose ψ h_step_hyp_23498 h_step_hyp_6334 using fun i => h_step_hyp_14894 E L K Ω (σ i) (z j) X hj hfd hX
  have hψ : ∀ i e, ψ i (algebraMap E L e) = algebraMap K Ω (σ i e) := fun i e => by
    simpa using congrArg (· e) (h_step_hyp_23498 i)
  let H : MvPolynomial (Fin 2) K := MvPolynomial.map (algebraMap E K) G
  have hH : H ≠ 0 := fun h => hP.2.1
    (MvPolynomial.map_injective _ (algebraMap E K).injective (h.trans (map_zero _).symm))
  let S : Set (Fin 2 → Ω) := {w | w j = X ∧ MvPolynomial.aeval w H = 0}
  have h_mem_hyp_2430 : ∀ i, (fun m => ψ i (z m)) ∈ S := by
    intro i
    refine ⟨h_step_hyp_6334 i, ?_⟩
    have e1 : ψ i (MvPolynomial.aeval z G) =
        MvPolynomial.eval₂ ((ψ i).comp (algebraMap E L)) (fun m => ψ i (z m)) G := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
      rfl
    rw [hP.2.2.1, map_zero, h_step_hyp_23498 i] at e1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e1, MvPolynomial.eval₂_eq,
      MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [RingHom.comp_apply, h_le_hyp_8620 i _ (hk d)]
    rfl
  have hfin : S.Finite := ArtinGaloisNs922.mvpoly_poly_abs_exists_lem_2 X hX H hH j
  have := hfin.to_subtype
  obtain ⟨w₀, hw₀⟩ := Finite.exists_infinite_fiber fun i : ℕ => (⟨_, h_mem_hyp_2430 i⟩ : S)
  let I : Set ℕ := (fun i : ℕ => (⟨_, h_mem_hyp_2430 i⟩ : S)) ⁻¹' {w₀}
  have hI : I.Infinite := Set.infinite_coe_iff.mp hw₀
  have h_eq_hyp_8394 : ∀ i ∈ I, ∀ m, ψ i (z m) = w₀.1 m := fun i hi m =>
    congrFun (congrArg Subtype.val (Set.mem_singleton_iff.mp hi)) m
  let L' : IntermediateField K Ω := IntermediateField.adjoin K (Set.range w₀.1)
  have hmem : ∀ i ∈ I, ∀ x : L, ψ i x ∈ L' := fun i hi x =>
    ArtinGaloisNs922.artin_galois_mem_lem_514 (E := E) (ψ i) L'.toSubfield (Set.range z) hP.1
      (fun e => by rw [hψ]; exact L'.algebraMap_mem _)
      (by
        rintro _ ⟨m, rfl⟩
        rw [h_eq_hyp_8394 i hi m]
        exact IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩) x
  have h_mem_hyp_390 : X ∈ L' := w₀.2.1 ▸ IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.Transcendental K L' :=
    ⟨⟨⟨X, h_mem_hyp_390⟩, (transcendental_algebraMap_iff (R := K) (A := Ω) (S := L')
      Subtype.val_injective).mp hX⟩⟩
  have hgen : ∀ i ∈ I, ∃ ρ' : B →+* L', CoreArithmeticNs18 ((σ i).comp t) ρ' := by
    intro i hi
    let ρ' : B →+* L' := ((ψ i).comp ρ).codRestrict L' fun b => hmem i hi (ρ b)
    refine ⟨ρ', ?_, ?_⟩
    · refine RingHom.ext fun x => Subtype.ext ?_
      have h1 := congrArg (· x) h_step_hyp_20206.1
      simp only [RingHom.comp_apply] at h1
      change ψ i (ρ (algebraMap A B x)) = algebraMap K Ω (σ i (t x))
      rw [h1, hψ]
    · let M := IntermediateField.adjoin K (Set.range ρ')
      have hM : ∀ x : L, ψ i x ∈ M.map L'.val := fun x =>
        ArtinGaloisNs922.artin_galois_mem_lem_514 (E := E) (ψ i) (M.map L'.val).toSubfield (Set.range ρ) h_step_hyp_20206.2
          (fun e => by rw [hψ]; exact (M.map L'.val).algebraMap_mem _)
          (by
            rintro _ ⟨b, rfl⟩
            change _ ∈ M.map L'.val
            rw [IntermediateField.mem_map]
            exact ⟨ρ' b, IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩, rfl⟩) x
      have hL : L' ≤ M.map L'.val := IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨m, rfl⟩
        rw [← h_eq_hyp_8394 i hi m]
        exact hM _)
      refine eq_top_iff.mpr fun y _ => ?_
      have hy := hL y.2
      rw [IntermediateField.mem_map] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      have : x = y := Subtype.ext hxy
      exact this ▸ hx
  have hsub : (fun i => (σ i).comp t) '' I ⊆
      {t' : A →+* K | t' g ≠ 0 ∧ ∃ ρ' : B →+* L', CoreArithmeticNs18 t' ρ'} := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(map_ne_zero (σ i)).mpr core_arithmetic_eq_lem_3266, hgen i hi⟩
  refine (hI.image fun i _ i' _ h => hσ ?_) ((h_step_hyp_57458 K L' ‹_›).subset hsub)
  simpa using congrArg (· a) h

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
