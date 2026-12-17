import Proofs.Matrix.MatrixIdealComplex2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Padic.PadicMatrixDet10
import Proofs.Matrix.MatrixIdealLocalRingExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs3383
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
theorem aux_lem_6760 (aux_sym_7314 : auxDef_6781) (aux_sym_4847 : auxDef_12116) (aux_sym_5086 : aux_sym_7947) (el : aux_sym_8539) (eps : ringHomSumDef) (aux_sym_2674 : ringHomDef_30) (aux_sym_5134 : ringHomDef_80) (nb : ringHomDef_182) (span : mvpolyRingHomCoprimeDef_2) (inc : idealRingHomSubringDef_4)
    (aux_sym_2397 : submonoidDef) (aux_sym_5213 : auxDef_5784) (aux_sym_9470 : auxDef_11257) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (aux_sym_3150 : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) : auxDef_3143 := aux_sym_6671.aux_sym_4504.AuxNs5550.up (
  aux_lem_13796 (aux_lem_19660 (aux_lem_30201 inc)) <| aux_lem_13796 (aux_lem_19660 aux_sym_2397) <| aux_lem_13796 aux_sym_5213 <| aux_lem_13796 aux_sym_9470 <| aux_lem_13796 (aux_lem_14530 ⟨aux_sym_7314, aux_sym_4847, aux_sym_5086, el, eps, aux_sym_2674, aux_sym_5134, nb, span⟩) <|
    of_prime_lem_150 fun D _ p _ e _ h3 _ κ _ aux_sym_9470 _ aux_sym_5213 _ aux_sym_2397 _ inc k E₀ r M aux_sym_3979 a ha U φ I aux_sym_4565 n g m f v => by
  obtain ⟨c1, c2, -⟩ := aux_sym_5213 k E₀ r
  have hs : ∀ g ∈ aux_sym_7044 e.H e.μ e.ringHomDef_149, g ∈ aux_sym_4240 e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | aux_sym_5270
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (aux_sym_2397 k ⟨⟨aux_sym_4240 e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.ringHomDef_149.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (aux_sym_9470 k E₀ aux_sym_5270 r)).ge m
  let J : aux_sym_8064 e k := ⟨M, aux_sym_3979, a, ha, U, φ, I, aux_sym_4565, n⟩
  refine κ.aux_sym_1032 r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.aux_sym_638 r (aux_lem_13321 al) on
  have P := κ.aux_decl_88.2.1
  have i : ringHomSubringDef e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : aux_sym_5566.AuxStruct77 e.H ℂ := e.hH.1.aux_sym_1573 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.subring_complex_eq_lem aux_sym_3546 e (B.aux_iff_lem_91.1 (B.mem_of_norm_lem_14 h3 aux_sym_9735 aux_sym_3150 (aux_mem_lem_2260 h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← aux_eq_lem_7028]
        exact of_prime_lem_86 e.aux_sym_7617.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.aux_sym_1252 (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.aux_sym_9570 _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.aux_lem_3476 m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.aux_lem_3476 m₁
    have : aux_sym_4323 e ε * g₁ = t * h₀ := eq_of_complex_lem_511 on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change aux_sym_4323 e ε ∈ _
    rw [← mul_one (aux_sym_4323 e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (aux_sym_5566.aux_lem_7219 ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.aux_sym_6437 J
  obtain ⟨y, ⟨aux_sym_2778, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.aux_sym_4565 b i a2 aux_lem_21191 d1
  obtain ⟨x, ⟨x1, aux_sym_9368⟩, -⟩ := t.un _ _ z G _ _ P κ.aux_sym_4565 b (aux_lem_10691 I.fr.1 z) (aux_decl_667 I.fr.2.1 z) (of_ring_hom_lem_100 z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.aux_decl_88.2.2.1.isPrime (aux_sym_2778.trans x1.symm)
  rw [← t.hm.1.aux_sym_4775, aux_sym_2778, show z.comp J.U.j = _ from s] at c
  refine κ.aux_sym_110 (J := J) r m (hs _ (aux_lem_4235 (aux_mem_lem_2149 κ.aux_sym_1573 m) m')) ⟨s, α, E, ε, aux_lem_13321 al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (det_lem_27 (aux_lem_8359 κ.aux_sym_1573 m))]
  exact aux_lem_28918 (aux_lem_28225 aux_sym_9368) (aux_lem_28918 c (aux_lem_30639 g' y2)))
end aux_sym_6671.aux_sym_6390.AuxNs3383
