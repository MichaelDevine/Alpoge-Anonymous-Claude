import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq15
import Proofs.MvPolynomial.MvpolyIdealRingHomLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C.aux_sym_7683
open MvPolynomial NumberField Module IntermediateField aux_sym_4033 aux_sym_7646.BirationalCaseInternal aux_sym_7646.B aux_sym_7646.B.AuxNs6787
variable {N n d c : ℕ} {K : Type} [Field K] [NumberField K]

def Q (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure K))) (I : Ideal (aux_sym_123 N K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
      RingHom.ker (aeval t : _ →ₐ[AlgebraicClosure K] R) = P

theorem aux_sym_110 (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) (fb : linearMapIdealAlgHomDef) (ge : AuxNs48) (aux_sym_8265 : auxDef_10629) (pb : algHomDef_204) {S} {B : ℝ} {I : Ideal (aux_sym_123 N K)}
    (g : BirationalCaseInternal.AuxNs168 n d S I) (h : numberFieldMvpolyFinrankDef_72 n c B I) : n + 1 ≤ N ∧ ∃ χ : aux_sym_123 (n + 1) K, χ ≠ 0 ∧ χ.totalDegree ≤ c ∧
      (∀ α, Height.logHeight₁ (χ.coeff α) ≤ B) ∧ ∃ P ∈ (Ideal.span {map (algebraMap K (AlgebraicClosure K)) χ}).minimalPrimes, Q P I := by
  classical
  let Ω := AlgebraicClosure K
  obtain ⟨L, R, _, _, _, _, _, x, t, χ, lc, fx, gt, c0, aux_sym_1771, aux_sym_7769, ht⟩ := h
  have aux_sym_5355 : AuxNs6188 n d 0 0 (I.map (map (algebraMap K L))) := up aux_sym_6682 fb ⟨g.2.1, g.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _,
    fun k _ φ y aux_sym_3129 z => (g.1.smooth k φ y aux_sym_3129 z).imp fun w q => ⟨1, q.1, q.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨s, aux_sym_4243, e⟩ := aux_sym_425 aux_sym_6682 gb ge aux_sym_5355
  obtain ⟨R₀, _, _, x₀, g₀, r₀, u₀⟩ := pb N n d L s _ aux_sym_4243 (by rw [alg_hom_eq_lem_33 fb, e]; exact (aux_sym_9431 aux_sym_6682 (up aux_sym_6682 fb aux_sym_5355)).2.1)
  have aux_sym_5889 : auxDef_704 (Subtype.val : s → _) x := ⟨⟨fun z => g₀.1.1 (funext fun l => ((aux_sym_9431 aux_sym_6682 aux_sym_5355).2.2 l ((fx.1 _ 1 (isHomogeneous_X L l)).2 (by simp [z]))).elim),
    fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e)).trans (fx.1 p k h)⟩, fx.2⟩
  obtain ⟨pt, -, un, ex⟩ := aux_sym_8265 N d L R s _ x aux_sym_4243.1 aux_sym_5889
  obtain ⟨ε⟩ := un R₀ x₀ g₀
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨⟨R', _, _, j, li⟩, ex⟩ := ex Ω φ.toRingHom
  have aux_sym_423 := (ex R' j (fun a h => (IntermediateField.mem_bot.1 (u₀ _ (h.algHom ε.toAlgHom))).elim fun b q => IntermediateField.mem_bot.2 ⟨b, ε.injective ((ε.commutes b).trans q)⟩) li).1
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have e' : aux_decl_279 (gen (aux_sym_10091 φ.toRingHom (Subtype.val : s → _))) = I.map (map (algebraMap K Ω)) := (alg_hom_eq_lem_33 fb _).trans (by
    rw [e, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).trans (congrArg (map · p) φ.comp_algebraMap)))
  have aux_sym_7835 : ∀ p, aeval (j ∘ t) (map φ.toRingHom p) = j (aeval t p) := RingHom.congr_fun (show (aeval (j ∘ t) : _ →ₐ[Ω] R').toRingHom.comp (map φ.toRingHom) = j.comp (aeval t : _ →ₐ[L] R).toRingHom from
    ringHom_ext (fun a => by simp [li.1]) fun i => by simp)
  have gt' : adjoin Ω (Set.range (j ∘ t)) = ⊤ := top_le_iff.1 (li.2.1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff L t a).1 (gt.ge trivial)
    exact (mem_adjoin_range_iff Ω _ _).2 ⟨map φ.toRingHom p, map φ.toRingHom q, by rw [aux_sym_7835, aux_sym_7835, map_div₀]⟩)))
  have fx' : auxDef_3164 (I.map (map (algebraMap K Ω))) (j ∘ x) := ⟨fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e')).symm.trans (aux_sym_423.1.2 p k h), aux_sym_423.2⟩
  have mm : map φ.toRingHom (map (algebraMap K L) χ) = map (algebraMap K Ω) χ :=
    (MvPolynomial.map_map _ _ χ).trans (congrArg (map · χ) φ.comp_algebraMap)
  refine ⟨?_, χ, c0, aux_sym_7769, ht, _, mvpoly_lem_11 (j ∘ t) gt' (li.2.2.trans (ε.trdeg_eq.trans r₀))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K Ω).injective)).2 c0) (by rw [← mm, aux_sym_7835, aux_sym_1771, map_zero]), R', _, _, _, _, fx', gt', rfl⟩
  have on := ((aux_sym_6682 N L _).2.2.2.1 R (algebraMap L R) x).1.2 pt.1
  obtain ⟨w, hw, -⟩ := g.1.smooth R ((algebraMap L R).comp (algebraMap K L)) x on.1 fun f m =>
    (eval₂_map (algebraMap K L) x (algebraMap L R) f).symm.trans (on.2 _ (e.ge (Ideal.mem_map_of_mem _ m)))
  simpa using hw.fintype_card_le_finrank
end aux_sym_7646.C.aux_sym_7683

namespace aux_sym_7646.C
open NumberField Module aux_sym_7646.B
theorem aux_lem_14613 : AuxStruct259 → idealDef_41 → idealExpFinsetDef := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.fld_1204 f g).2 a b).1
  have mu := fun f g a b => ((o.fld_1204 f g).2 a b).2.1
  have aux_sym_9569 := fun f g a b => ((o.fld_1204 f g).2 a b).2.2.1
  have c1 := ad _ _ cc (Computable.const 1)
  refine ⟨fun σ => 16 * σ ^ 2 * (c σ + 1) * (c σ + 1) ^ σ + c σ, ad _ _ (mu _ _ (mu _ _ (mu _ _ (Computable.const 16)
    (aux_sym_9569 _ _ Computable.id (Computable.const 2))) c1) (aux_sym_9569 _ _ c1 Computable.id)) cc, fun σ N n d K _ _ S l => ?_⟩
  have k := fun I g => aux_sym_7683.aux_sym_110 o.sat o.gen o.field o.aux_sym_9916 o.fld_2073 o.fld_577 g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ aux_sym_4033.AuxNs954.aux_decl_449 S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [aux_sym_4033.AuxNs954.aux_decl_449, Real.log_abs]
    linarith
  have c0 : (0 : ℝ) ≤ c σ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.fld_200 K ((c σ + 1) * aux_sym_4033.AuxNs954.aux_decl_449 S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := aux_sym_7683.aux_decl_297 (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => BirationalCaseInternal.AuxNs168 n d S J ∧ aux_sym_7683.Q P J, (Nat.cast_le.2 Finset.card_image_le).trans f1, fun I g => ?_⟩
  obtain ⟨-, χ, x0, aux_sym_7769, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => BirationalCaseInternal.AuxNs168 n d S J ∧ aux_sym_7683.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := AuxNs6787.aux_sym_369 t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 aux_sym_7769 (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, AuxNs6787.aux_sym_8472 f₁ η w⟩
end aux_sym_7646.C
