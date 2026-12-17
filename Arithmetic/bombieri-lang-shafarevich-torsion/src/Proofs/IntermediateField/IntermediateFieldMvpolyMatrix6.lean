import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly2
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646
namespace AuxNs5361

theorem aux_decl_173 (aux_sym_1352 : AuxStruct206) {s N c d : ℕ} {L : Type} [Field L] {F : aux_sym_6570 s N L} (h : ringHomEvalDef_3 c (aux_sym_6351 d F)) (t : ∃ I, (aux_decl_537 I F).det ≠ 0) :
    AuxNs6688 c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (aux_sym_1352.aux_sym_6351 s N d).1
  have e2 : aux_sym_6351 d (map e F) = aux_sym_10091 e (aux_sym_6351 d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, aux_sym_10091, coeff_map, coeff_map, hj]
  have r : AuxNs257 c (aux_sym_6351 d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((aux_sym_1352.gen N L _ (aux_sym_6351 d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((aux_sym_1352.aux_sym_6299 s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end AuxNs5361
open aux_sym_4033.AuxNs479

theorem aux_lem_20035 : AuxStruct206 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → auxDef_13762 → Base → aux_sym_4033.algHomComapDef_2 → aux_sym_4033.derivationAlgHomSumDef → derivationMatrixDetDef_9 → derivationAlgHomCoeffDef → AuxNs1184 := by
  intro aux_sym_1352 aux_sym_572 sl aux_sym_10261 nd ld ci aux_sym_9323 s' N n d a' b' c₀ θ 𝒞 aux_sym_5495 k K _ _ _ _ F 𝒯 aux_sym_6514 fin mod
  have aux_sym_6682 := aux_sym_1352.aux_sym_6299 s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have aux_sym_1102 := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 aux_sym_6514
  obtain ⟨p, τ, g1, aux_sym_8671, ind, s1, hD⟩ := aux_sym_10261 s' N (N - (n + 1)) d k K F (AuxNs5361.aux_decl_173 aux_sym_1352 (𝒞.basic _ _ aux_sym_1102).2.1.2.1 (𝒞.basic _ _ aux_sym_1102).2.2)
  obtain ⟨q, g, hs, hO⟩ := aux_sym_9323 s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F aux_sym_6514).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = aux_sym_3875 at s1 hD hs hO aux_sym_1102 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((aux_sym_6299 g1.val aux_sym_3875).coeff α) := fun α => ((aux_sym_572 k _).1 _ _).2 fun D h => by
    rw [← ((aux_sym_6682 _ (aux_sym_6299 g1.val aux_sym_3875)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : aux_sym_62 τ i = 1 := Fin.cases (motive := fun i => aux_sym_62 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, aux_sym_6299 (g1⁻¹ * g j).val (aux_sym_6299 g1.val aux_sym_3875) = aux_sym_6299 (g j).val aux_sym_3875 := fun j => by
    rw [(aux_sym_6682 _ aux_sym_3875).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 aux_sym_5495 p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (aux_sym_6299 g1.val aux_sym_3875)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ aux_sym_3875 g1 aux_sym_1102)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ aux_sym_3875 g1 aux_sym_8671 s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : auxDef_33 k ⊤ (aux_sym_6299 g1.val aux_sym_3875) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, aux_eq_lem_5156] at core
  obtain ⟨r, f, aux_sym_1305, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, aux_sym_1305, alg, fun O aux_sym_7136 => hn O _ ?_⟩
  rintro O' rfl i
  have h_step_20901 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact aux_sym_7136 a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' h_step_20901 i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' h_step_20901 hT
    obtain ⟨α, M', aux_sym_3055, aux_sym_2416⟩ := c2 j good
    choose c c1 aux_sym_10146 using hc
    refine aux_lem_2887 z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (aux_sym_2416 D b).trans (aux_sym_10146 (α b) D)) aux_sym_3055
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 aux_sym_10146 using fun b => ld k K O' (y b) h_step_20901
    refine aux_lem_2887 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (aux_sym_10146 b D)).trans (aux_sym_7409 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end aux_sym_7646
