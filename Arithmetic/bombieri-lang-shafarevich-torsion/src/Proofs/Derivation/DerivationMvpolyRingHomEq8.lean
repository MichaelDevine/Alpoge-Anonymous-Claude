import Proofs.General.AuxDefs4
import Proofs.NumberField.NumberFieldFinrankIdealLe5
import Proofs.MvPolynomial.MvpolyMatrixDetEq23

set_option autoImplicit false
open MvPolynomial aux_sym_4033
namespace aux_sym_7646

theorem DerivationMvpolyNs6.aux_sym_226 {σ : AuxNs38} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : complexDef_8 σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → aux_sym_123 σ.N' A) (P : AuxNs4935 σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖complex_aux_5 ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖complex_aux_5 ϑ δ G' P φ v‖ := by
  have e : ∀ w, aux_decl_308 δ G' φ (c • w) = c • aux_decl_308 δ G' φ w := fun w => by
    simp only [aux_decl_308, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [complex_aux_5, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem aux_lem_33498 : AuxStruct3 → auxDef_8798 → mvpolyComplexDerivDef_4 → auxDef_10510 → algHomComplexNormDef_2 := by
  intro o aux_sym_3644 sl co s N n d u u' e
  obtain ⟨B₂, e₂, aux_sym_3389, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.aux_sym_6351 s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu aux_sym_425
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, aux_sym_10729, hs⟩ := aux_sym_3644 k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ aux_sym_6736 aux_sym_9724 hc => ?_⟩
  have aux_sym_7579 : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ aux_sym_7579 fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear aux_sym_7579
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have aux_sym_1508 := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A (AuxStruct7 s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ aux_sym_425
  have aux_sym_2616 := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have aux_sym_1143 : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), aux_sym_333 ϑ (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G') (fun w => P.aux_sym_10091 (Φ w : A →+* ℂ)) w v =
      complex_aux_5 ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => aux_sym_2616 p δ (v i) w (v i) fun x => aux_sym_1508 x _)
  have mu' := ((o.aux_sym_6299 s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => aux_sym_3740.aux_decl_458 (Φ y : A →+* ℂ) g (((o.aux_sym_6351 s N d).2 A F mu).2.1 g)
  generalize aux_sym_6299 g.val F = F' at *
  have aux_sym_4723 := (o.aux_sym_6299 s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : aux_sym_10091 (Φ w : A →+* ℂ) (aux_sym_6351 d F') = aux_sym_6351 d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [aux_sym_10091, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (aux_decl_308 δ (aux_sym_6351 d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [aux_decl_308, aux_sym_10091, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_step_19978 : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 aux_sym_9724).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨aux_sym_3740.aux_decl_179 _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (mvpolyRingHomCoeffDef F' (e.φ t))‖ / (B₂ * R ^ e₂)) aux_sym_6736 (by positivity) (fun b α => ⟨by
      rw [aux_sym_10091, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : AuxStruct7 s N d → aux_sym_7951 N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => aux_sym_1508 x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_step_19978]
      exact (inv_mul_le_one₀ aux_sym_9724).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (aux_sym_4723.2.2.2.2 d mu') aux_sym_6736 (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [aux_sym_4723.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [aux_sym_1143, aux_sym_1143, DerivationMvpolyNs6.aux_sym_226, h_step_19978] at h
  refine (NumberFieldFinrankNs12.aux_sym_307 p0 aux_sym_9724 h).trans (le_of_eq ?_)
  congr 2
  ring

end aux_sym_7646
