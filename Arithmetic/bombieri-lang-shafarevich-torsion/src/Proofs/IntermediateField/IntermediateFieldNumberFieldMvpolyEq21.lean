import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff12
set_option autoImplicit false

open MvPolynomial NumberField aux_sym_4033

namespace aux_sym_7646
namespace AuxNs3133
open aux_sym_4033.aux_sym_5752

theorem aux_sym_2417 {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : finsetSumDef_19 s N d → A) : map f (sumDef_192 x) = sumDef_192 fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] finsetSumDef_19 sumDef_192 aux_sym_6299

theorem aux_sym_1403 {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : AuxNs32 A t) : AuxNs32 B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem aux_sym_90 (aux_sym_6682 : derivationMvpolyMatrixDef_5) {s N n d a b : ℕ} {θ : aux_sym_318 N (AuxStruct7 s N d)} (𝒞 : aux_sym_371 s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : finsetSumDef_19 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (aux_sym_10535 : ¬ 𝒞.P K (sumDef_192 x)) :
    ∃ u : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : finsetSumDef_19 s N d → F),
      (∀ P : MvPolynomial (finsetSumDef_19 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (sumDef_192 y) := by
  let f : MvPolynomial (finsetSumDef_19 s N d) ℚ →+* K := (aeval x : MvPolynomial (finsetSumDef_19 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.aux_sym_7162 (MvPolynomial (finsetSumDef_19 s N d) ℚ ⧸ RingHom.ker f) K (sumDef_192 fun α => Ideal.Quotient.mk _ (X α))
    ((aux_sym_6682 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ aux_sym_7755 y h ne p => aux_sym_10535 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (finsetSumDef_19 s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne aux_sym_7755 (by
    rw [aux_sym_2417]
    exact (congrArg (fun t => 𝒞.P F (sumDef_192 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [aux_sym_2417] at r
  exact (congrArg (fun t => 𝒞.P K (sumDef_192 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (aux_sym_6682 : derivationMvpolyMatrixDef_5) (aux_sym_2758 : auxDef_9113) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (finsetSumDef_19 s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : finsetSumDef_19 s N d → F),
      (AuxNs6688 c d O (sumDef_192 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := aux_sym_2758 s N c d
  refine ⟨e.t, fun l => mvpolyRingHomCoeffDef (sumDef_192 (X : finsetSumDef_19 s N d → MvPolynomial (finsetSumDef_19 s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_6682 s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (sumDef_192 y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← aux_sym_1112 α]
      exact h _
    · by_cases m : β ∈ finsetSumDef_19 s N d
      · have e := aux_sym_1112 ⟨β, m⟩
        rw [show (sumDef_192 y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, mvpolyRingHomCoeffDef (sumDef_192 y) (e.φ l) = aeval y (mvpolyRingHomCoeffDef (sumDef_192 (X : finsetSumDef_19 s N d → MvPolynomial (finsetSumDef_19 s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (finsetSumDef_19 s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (finsetSumDef_19 s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((aux_sym_6682 s N _ (sumDef_192 (X : finsetSumDef_19 s N d → MvPolynomial (finsetSumDef_19 s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [aux_sym_2417, e'] at h
    rw [h, hf]
  rw [e.good F O (sumDef_192 y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end AuxNs3133
open AuxNs3133 aux_sym_4033.aux_sym_5752

theorem aux_lem_23356 : AuxStruct206 → auxDef_9113 → AuxNs1184 → aux_sym_4033.intermediateFieldNumberFieldFinrankDef_38 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → AuxNs3918 → intermediateFieldNumberFieldMvpolyDef_5 → AuxStruct92 := by
  intro aux_sym_1352 aux_sym_2758 fb aux_sym_10434 sh sp st s N n d a b c₀ θ 𝒞 aux_sym_5495 r
  have aux_sym_6682 := aux_sym_1352.aux_sym_6299
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, aux_sym_1573⟩ := elim aux_sym_6682 aux_sym_2758 s N (N - (n + 1)) d
  have aux_sym_5955 : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => aux_sym_7407.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (finsetSumDef_19 s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (sumDef_192 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → AuxNs6688 (N - (n + 1)) d O (sumDef_192 y)) → numberFieldFinrankAlgHomDef_33 c M (sumDef_192 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => aux_sym_1403 (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases aux_sym_3843 : 𝒞.P K (sumDef_192 x)
    swap
    · obtain ⟨u, u0, h⟩ := aux_sym_90 aux_sym_6682 𝒞 x top aux_sym_3843
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((aux_sym_1573 F ⊤ y).1 (go ⊤ (aux_sym_5955 (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (aux_sym_7407.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, aux_sym_7407]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, aux_sym_208 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, aux_sym_1305, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 aux_sym_5495 ℚ K (sumDef_192 x) _ aux_sym_3843 ((Set.toFinite _).image _) fun T u O o v => ⟨sumDef_192 x, 1,
      (aux_sym_1573 K O x).2 ((tt O o).1 ⟨T, u, v⟩), (aux_sym_6682 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := aux_sym_10434 K _ q p m x ψ τ f top z ind aux_sym_1305 fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_step_42661, h3⟩ := aux_sym_373 a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, aux_sym_1247⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => aux_sym_1403 (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (aux_sym_1573 F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans h_step_42661, fun α => aux_sym_1403 aux_sym_1247 (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : finsetSumDef_19 s N d → K, sumDef_192 y = F := ⟨_, ((aux_sym_6682 s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end aux_sym_7646
