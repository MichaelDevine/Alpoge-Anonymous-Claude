module
public import Proofs.Polynomial.PolyRingHomPrimeEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem alg_hom_eq_zero_lem_18 {G : (AuxNs2295 p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (aux_decl_642 G) = 0)
    (h1 : aevalAeval x y (derivative (aux_decl_642 G)) ≠ 0) :
    ∃ z : AuxNs2295 p K, wittRingHomCoeffDef z = y ∧ (ringHomDef_71 (algebraMap k K) G).evalEval (aux_sym_8355 x) z = 0 := by
  have hg : aevalAeval x y (derivative (aux_decl_642 G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨aux_sym_2525 y (-aevalAeval x y (polyRingHomDef_3 G) / aevalAeval x y (derivative (aux_decl_642 G)) ^ p),
    aux_eq_lem_10936 _ _, aux_eq_lem_8416 ?_ ?_⟩
  · rw [alg_hom_lem_64, aux_eq_lem_15928, aux_eq_lem_10936, h0, map_zero]
  · rw [alg_hom_eq_lem_383, aux_eq_lem_10936, aux_eq_lem_5688, aux_eq_zero_lem_1013, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem aux_eq_zero_lem_953 {G : (AuxNs2295 p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (aux_decl_642 G) = 0)
    (h1 : aevalAeval x y (derivative (aux_decl_642 G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (AuxNs2295 p k) A) (M : AuxNs5611 p k K A) (z : A),
      M.aux_sym_363 = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, h_step_18726, hz⟩ := alg_hom_eq_zero_lem_18 h0 h1
  let I : Ideal (AuxNs2295 p k)[X][Y] := Ideal.span {G}
  have h_step_37741 : G ∈ I := Ideal.subset_span rfl
  let aux_sym_3665 : (AuxNs2295 p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom wittRingHomCoeffDef))
  have h_step_5645 : ∀ Q, aux_sym_3665 Q = aevalAeval x y (aux_decl_642 Q) := fun _ => rfl
  let aux_sym_1104 : (AuxNs2295 p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I aux_sym_3665 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_step_5645 G, h0, mul_zero]
  let J := RingHom.ker aux_sym_1104
  have : J.IsPrime := RingHom.ker_isPrime aux_sym_1104
  have aux_sym_5952 : ∀ s : J.primeCompl, aux_sym_1104 s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := aux_sym_1104)
    fun s => isUnit_iff_ne_zero.mpr (aux_sym_5952 s)
  have h_step_23599 : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (aux_decl_642 Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, aux_sym_1104, Ideal.Quotient.lift_mk, h_step_5645]
  let f : (AuxNs2295 p k)[X][Y] →ₐ[AuxNs2295 p k] A :=
    (IsScalarTower.toAlgHom (AuxNs2295 p k) ((AuxNs2295 p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have h_step_34161 : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (AuxNs2295 p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr h_step_37741, map_zero]
  let h_step_21994 : (AuxNs2295 p k)[X][Y] →+* AuxNs2295 p K :=
    (evalEvalRingHom (aux_sym_8355 x) z).comp (mapRingHom (mapRingHom (aux_decl_402 (algebraMap k K))))
  have h_step_36838 : ∀ Q, h_step_21994 Q = (ringHomDef_71 (algebraMap k K) Q).evalEval (aux_sym_8355 x) z := fun _ => rfl
  let aux_sym_5027 : (AuxNs2295 p k)[X][Y] ⧸ I →+* AuxNs2295 p K := Ideal.Quotient.lift I h_step_21994 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_step_36838 G, hz, mul_zero]
  have hc0 : ∀ a, wittRingHomCoeffDef (aux_sym_5027 a) = aux_sym_1104 a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [aux_sym_5027, aux_sym_1104, Ideal.Quotient.lift_mk, h_step_36838, h_step_5645, alg_hom_lem_64, aux_eq_lem_15928, h_step_18726]
  let hom : A →+* AuxNs2295 p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := aux_sym_5027)
    fun s => aux_iff_lem_14.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (aux_sym_5952 s))
  have halg : ∀ l : AuxNs2295 p k,
      algebraMap (AuxNs2295 p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (AuxNs2295 p k) ((AuxNs2295 p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      aux_sym_6228 := fun l => by rw [halg, h_step_23599]; simp [aux_decl_642]
      fld_2841 := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (aux_sym_5952 s)
      fld_2538 := fun D hD h_step_14152 => hD.aux_eq_zero_lem_308 h_step_14152 hG
        (by rw [hf, h_step_23599, aux_eq_lem_3447]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨h_step_30217, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (AuxNs2295 p k)[X][Y] ⧸ I)
          refine ⟨h_step_30217, Qs, ?_, ?_⟩
          · rw [hf, h_step_23599, ← h_step_5645]
            simpa only [← hQs, aux_sym_1104, Ideal.Quotient.lift_mk] using aux_sym_5952 s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      fld_789 := ⟨
        { hom := hom
          fld_985 := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := wittRingHomCoeffDef.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          alg_hom_fld_17 := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, aux_sym_5027, Ideal.Quotient.lift_mk, h_step_36838]
            simp [ringHomDef_71] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [h_step_34161, h_step_23599]
    simp [aux_decl_642]
  · show red (f X) = y
    rw [h_step_34161, h_step_23599]
    simp [aux_decl_642]

end aux_sym_5167.aux_sym_3096
