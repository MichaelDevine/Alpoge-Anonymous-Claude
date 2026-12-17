import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.NumberField.NumberFieldValuationMatrixEq3
set_option autoImplicit false

namespace aux_sym_4033
open MvPolynomial NumberField IsDedekindDomain
namespace AuxNs6148
variable {n : ℕ}
theorem aux_lem_4087 {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : mvpolyDef_82 F) : mvpolyDef_82 (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem eq_of_mvpoly_matrix_lem_6 {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (aux_sym_6682 : derivationMvpolyMatrixDef_4) {K : Type} [Field K]
include aux_sym_6682
theorem aux_sym_113 (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [eq_of_mvpoly_matrix_lem_6, (aux_sym_6682 n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : AuxNs6688 O G) : AuxNs6688 O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := AuxNs6148.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((aux_sym_6682 n O F).2.2.2.2.2.1 K O.subtype).1, e],
    aux_lem_4087 ((O.valuation_eq_one_iff a₀).2 v) ((aux_sym_6682 n O F).2.2.2.2.1 m₀ s)⟩
end AuxNs6148

theorem aux_lem_13449 : auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → numberFieldIdealFinsetDef_2 → numberFieldFinrankAlgHomDef_4 → AuxNs1830 → AuxNs2143 → auxDef_4835 := by
  classical
  intro el aux_sym_6682 gi aux_sym_3428 sh aux_sym_8265 aux_sym_9440 n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := aux_sym_8265 n r
  obtain ⟨c₂, g2⟩ := aux_sym_8265 1 r
  obtain ⟨c, hc⟩ := aux_sym_9440 n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF aux_sym_8744 => ?_⟩
  obtain ⟨P0, D1, aux_sym_8911⟩ := AuxNs6148.aux_sym_2804 S
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_sym_3428.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (aux_sym_3428.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := aux_sym_7635 O
      · exact ValuationSubring.mem_top _
      · exact (aux_sym_4725 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (AuxNs6148.aux_lem_1645 q)
  have aux_sym_4145 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (aux_sym_6682 n K F).1]
  have aux_sym_10448 : ∀ (α : Kˣ) (γ : GL (Fin n) K), mvpolyDef_82 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := aux_sym_8744 v₀ n0
    rw [AuxNs6148.aux_sym_113 aux_sym_6682 F a α g γ, ← q]
    exact AuxNs6148.aux_lem_4087 (Units.isUnit _) ((aux_sym_6682 n K _).2.2.2.2.1 _ (((aux_sym_6682 n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, aux_sym_1545⟩ := e.ne K F d0 hF (aux_sym_4145 ▸ aux_sym_10448 1 1)
  obtain ⟨S₀, h₀⟩ := AuxNs6148.aux_sym_90 (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → AuxNs6688 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := aux_sym_8744 v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [aux_sym_4145]
      exact (gi n d e K _ F hF (AuxNs6148.aux_sym_303 _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, AuxNs6148.aux_sym_303 _ aux_sym_1545 k.1 k.2.1⟩
  choose a g aux_sym_9003 aux_sym_6212 using ch
  obtain ⟨s, hs⟩ := AuxNs6148.aux_sym_5205 K
  obtain ⟨γ, b, aux_sym_3389, aux_sym_3452, hb⟩ := g1 K hr S₀ g fun v m => (aux_sym_9003 v m).2
  obtain ⟨γ', b', h_step_18787, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (aux_sym_9003 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((aux_sym_6682 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos aux_sym_3389 h_step_18787) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := aux_sym_7635 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        AuxNs6148.aux_sym_303 _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (aux_sym_10448 α γ)).imp fun _ => t _⟩
    obtain ⟨u, aux_sym_10939⟩ := AuxNs6148.aux_sym_111 _ o
    obtain ⟨u1, aux_sym_8753⟩ := AuxNs6148.aux_sym_111 _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [AuxNs6148.aux_sym_113 aux_sym_6682 F (a v) α (g v) γ]
    refine AuxNs6148.move aux_sym_6682 _ (AuxNs6148.aux_sym_303 _ (Units.ne_zero _) (mm _ w.1) (AuxNs6148.aux_lem_7641 _ aux_sym_8753 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (aux_sym_6212 v fun m => aux_sym_4725 S v m aux_sym_10939)
    rw [mul_inv_rev, inv_inv]
    exact AuxNs6148.aux_lem_7641 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, aux_sym_5587⟩ := AuxNs6148.aux_sym_373 c D1 aux_sym_3389 h_step_18787 P0 aux_sym_3452 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [AuxNs6148.eq_of_mvpoly_matrix_lem_6, (aux_sym_6682 n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← aux_sym_8911]
  exact y.trans (mul_le_mul_of_nonneg_left aux_sym_5587 r.cast_nonneg)

end aux_sym_4033
