import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap
import Proofs.Derivation.DerivationMvpolyAlgHomEq
import Proofs.MvPolynomial.MvpolyRingHomSubring
import Proofs.MvPolynomial.MvpolyPolyRingHom25
import Proofs.Derivation.DerivationMvpolyLocalizationEq3
set_option autoImplicit false

namespace AuxNs6005.AuxNs663
open MvPolynomial Set AuxNs3482 AuxNs3482.B AuxNs3482.B.Z AuxNs6005.M aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47 aux_sym_5167.AuxNs333
open aux_sym_5167.V (AuxStruct13)
open Fintype (card)
theorem aux_decl_116 (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_sym_7180 : auxDef_12483 := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, aux_sym_4699, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := AuxNs3482.aux_decl_128 ι τ κ F g g Y b c aux_sym_4699
  have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  have l : auxDef_6344 g g ≤ T 8 g := by
    unfold auxDef_6344
    exact aux_decl_769 8 0 (.pow (.add (.add x x) .aux_sym_373) (.mul .aux_sym_373 (.pow (.add x .aux_sym_373) .aux_sym_373)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (aux_lem_8377 (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : AuxStruct13 K ℚ}
theorem aux_sym_2124 (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem aux_decl_40 : z.val 0 = 0 := (aux_sym_2124 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (aux_sym_2124 ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem aux_decl_613 {x : σ → K} {b : σ → ℚ} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have aux_sym_7235 : ((aeval x' P : z.A) : K) = aeval x P := aux_sym_5461 z.A.subtype x' P
  rw [← aux_sym_7235, aux_sym_2124, aux_sym_5461]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (aux_sym_2124 (x' i)).symm.trans (v i).2)⟩
theorem aux_sym_60 (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
variable [CharZero K] (lc : AuxNs245 z)
include lc
theorem aux_sym_138 (q : ℚ) : (q : K) ∈ z.A := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ _) (lc _ (natCast_mem _ _) (((aux_sym_2124 (q.den : z.A)).trans (map_natCast _ _)).trans_ne (Nat.cast_ne_zero.2 q.den_ne_zero)))
def aux_sym_6198 : Subalgebra ℚ K := ⟨z.A.toSubsemiring, aux_sym_138 lc⟩
theorem fin {a : K} (m : a ∈ z.A) (h : IsAlgebraic ℚ a) : a = (z.val a : ℚ) := by
  have m' := sub_mem m (aux_sym_138 lc (z.val a))
  refine sub_eq_zero.1 (nz m' ((aux_sym_6198 lc).inv_mem_of_algebraic (x := ⟨_, m'⟩) (h.sub (isAlgebraic_algebraMap (z.val a)))) ?_)
  have e : ∀ q : ℚ, z.φ ⟨q, aux_sym_138 lc q⟩ = q := fun q => eq_ratCast (z.φ.comp ((Rat.castHom K).codRestrict z.A (aux_sym_138 lc))) q
  exact (aux_sym_2124 ((⟨a, m⟩ : z.A) - (⟨_, aux_sym_138 lc (z.val a)⟩ : z.A))).trans (by rw [map_sub, e, ← aux_sym_2124, sub_self])
omit lc

theorem aux_sym_7063 : AuxNs3713 := by
  intro ι _ b S k G hk hG a e
  classical
  have aux_sym_1691 := aux_le_lem_4708 2 k
  have aux_sym_1120 : 65536 ≤ T 2 k := aux_lem_30024 2 k
  choose ρ h_step_45353 r d using fun i => AuxNs3579.aux_sym_947 ℚ S _ (b i) k (fun h => e (aux_sym_10828 h (aux_sym_8093 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : AuxStruct13 K ℚ), AuxNs245 z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, aux_sym_9536 (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then aux_sym_10828 (aux_lem_3994 (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), aux_lem_8377 (h_step_45353 i) (aux_decl_769 1 1 (Le.mul (j := 0) (.aux_decl_256 (aux_decl_116 k)) (.aux_decl_256 (aux_le_lem_4708 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have aux_sym_3482 := fun i => aux_decl_613 (z := z) (x := fun o : Option S => o.elim (x i) fun t : S => x t) (b := fun o => o.elim (b i) fun t : S => b t)
    (by rintro (_ | t) <;> exact v _) (pderiv none (ρ i))
  have ty : ∀ R, aux_sym_388 G R → aeval b R = 0 → aeval x R = 0 := fun R h_step_33566 h => by_contra fun n => n (nz (aux_decl_613 v R).1
    (aux_sym_10488 lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => aux_sym_10828 (A i) hG⟩ (fun h => e (aux_sym_10828 h (aux_le_lem_5015 (by omega) le_rfl)))
      ⟨1, R, aux_sym_8407, h_step_33566, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((aux_decl_613 v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := aux_sym_60 x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (aux_sym_5461 φ _ P).trans (by rw [option_eq_lem_9]; rfl)
  have h_step_11483 : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have h_step_1881 : ∀ i, aux_sym_9536 (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  have al : ∀ a : Ω, aux_sym_1701 (range fun t : S => β t) a := fun a => Subfield.closure_induction (p := fun a _ => aux_sym_1701 (range fun t : S => β t) a)
    (by rintro _ ⟨i, rfl⟩; obtain ⟨H, o, -, h⟩ := h_step_1881 i; exact aux_sym_1293 h (lead h_step_11483 o)) isAlgebraic_one (fun _ _ _ _ => .add) (fun _ _ => .neg)
    (fun _ _ => .inv) (fun _ _ _ _ => .mul) (top.ge (Subfield.mem_top a))
  have tb : IsTranscendenceBasis ℚ fun t : S => β t :=
    ⟨h_step_11483, fun s h => ((aux_iff_lem_877.1 h_step_11483).isTranscendenceBasis_iff_isAlgebraic.2 ⟨al⟩).2 s (aux_iff_lem_877.1 h)⟩
  choose D hD using fun s : S => AuxNs5267.aux_sym_2504.derivation_eq_lem_38 tb (Pi.single s 1)
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), fun a h => ?_, ⟨h_step_11483, c, h_step_1881⟩, fun f h => ?_,
    fun R h_step_33566 h => (map_eq_zero φ).1 ((aux_sym_5461 φ β R).trans (ty R h_step_33566 h))⟩
  · have m : a ∈ (aux_sym_6198 lc).comap φ.toRatAlgHom := aux_sym_216 ρ top al D hD (fun i m => (map_eq_zero φ).1 ((tr i _).trans (s i m)))
      (fun i o => d i (by rw [← (aux_sym_3482 i).2, ← tr, o, map_zero, aux_decl_40])) (fun i => (v i).1) (fun i => show φ _ ∈ z.A by
        rw [map_inv₀, tr]; exact lc _ (aux_sym_3482 i).1 ((aux_sym_3482 i).2.trans_ne (d i))) h
    exact IntermediateField.mem_bot.2 ⟨z.val (φ a), φ.injective ((map_ratCast φ _).trans (fin lc m (h.algHom φ.toRatAlgHom)).symm)⟩
  · rw [← (aux_decl_613 v f).2, ← aux_sym_5461, h, map_zero, aux_decl_40]

end AuxNs6005.AuxNs663
