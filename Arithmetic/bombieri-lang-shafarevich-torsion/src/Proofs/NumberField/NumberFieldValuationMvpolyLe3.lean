import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.NumberField.NumberFieldValuationMvpoly5
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_7037
open MvPolynomial NumberField IsDedekindDomain

theorem aux_sym_7054.aux_sym_373 (aux_sym_3452 : auxDef_12900) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (aux_sym_3389 : 0 < b) (h_step_18787 : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ aux_sym_2926 c₁ r D) (h' : (b' : ℝ) ≤ aux_sym_2926 c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ aux_sym_2926 c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have aux_sym_918 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have aux_sym_8729 : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le aux_sym_918 D1
  have ge : ∀ k, P * D ≤ aux_sym_2926 k r (P * D) := fun k => (aux_sym_3452 k 0 r r 0 _ 0 r1 aux_sym_8729).1
  have mu : ∀ k k', aux_sym_2926 k r (P * D) * aux_sym_2926 k' r (P * D) ≤ aux_sym_2926 (k + k' + 1) r (P * D) := fun k k' => (aux_sym_3452 k k' r r 0 _ 0 r1 aux_sym_8729).2.2.2.1
  have m : aux_sym_2926 c₁ r D ≤ aux_sym_2926 c₁ r (P * D) := (aux_sym_3452 c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) aux_sym_918)
  have a1 : (b : ℝ) * b' ≤ aux_sym_2926 (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ aux_sym_2926 (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have aux_sym_10678 : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos aux_sym_3389 h_step_18787) P0)) D1
  refine ⟨aux_sym_2926 (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), aux_sym_8729.trans (ge _), ((aux_sym_3452 c c r r 0 _ _ r1 aux_sym_10678).2.2.1 le_rfl le_rfl a2).trans
    ((aux_sym_3452 c _ r r 1 _ 0 r1 aux_sym_8729).2.2.2.2.2.2.1 (one_mul r).ge).1, (aux_sym_3452 _ 0 r r 0 _ 0 r1 aux_sym_8729).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem aux_lem_7500 : computableDef_20 → auxDef_12900 → auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → numberFieldIdealFinsetDef_2 → numberFieldFinrankAlgHomDef_4 → numberFieldFinrankFinsetDef_7 → finrankCoeffDef_2 → auxDef_4835 := by
  classical
  intro aux_sym_3549 h_step_36975 el aux_sym_6682 gi aux_sym_3428 sh ⟨cg, aux_sym_9338, aux_sym_8265⟩ ⟨cm, km, aux_sym_9440⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((aux_sym_3549 f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad aux_sym_9338 aux_sym_9338)) (.const 4), fun n d d3 K _ _ S F hF aux_sym_8744 => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := aux_sym_8265 (n + d) n (Nat.le_add_right n d)
  have g2 := aux_sym_8265 (n + d) 1 (by omega)
  have hc := aux_sym_9440 (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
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
  obtain ⟨γ, b, aux_sym_3389, aux_sym_3452, hb⟩ := g1 K S₀ g fun v m => (aux_sym_9003 v m).2
  obtain ⟨γ', b', h_step_18787, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (aux_sym_9003 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((aux_sym_6682 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos aux_sym_3389 h_step_18787) P0) hG fun O o => by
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
  obtain ⟨H, H1, H2, aux_sym_5587⟩ := aux_sym_7054.aux_sym_373 h_step_36975 (cm (n + d)) Module.finrank_pos D1 aux_sym_3389 h_step_18787 P0 aux_sym_3452 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [AuxNs6148.eq_of_mvpoly_matrix_lem_6, (aux_sym_6682 n K F).2.1] at y
  rw [aux_decl_449, ← aux_sym_8911]
  exact y.trans aux_sym_5587

end aux_sym_4033.aux_sym_7037
