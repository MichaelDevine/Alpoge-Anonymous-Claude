import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff

set_option autoImplicit false
noncomputable section
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set aux_sym_9017 aux_sym_9017.AuxNs4367
open AuxNs5946 (aux_sym_7787)

namespace aux_sym_7646.K.aux_sym_1994

theorem aux_sym_23 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (aux_sym_6643 : 0 < w) (aux_sym_3055 : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos aux_sym_6643 m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' aux_sym_3055 l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem aux_sym_6827 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (rel : aux_sym_9017.auxDef_3761) (pow : aux_sym_9017.auxDef_12860) (diag : derivationRingHomAlgHomDef_20) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (h_step_24963 : AuxStruct153 t D₀) (aux_sym_10732 : AuxStruct153 y D) (aux_sym_3431 : AuxNs360 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : aux_sym_2744 k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (aux_sym_8463 : IsTranscendenceBasis k u) (aux_sym_8248 : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : AuxNs216 ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : aux_sym_2916 Ω R} (good : algHomDef_37 k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (aux_sym_7980 D₀ u) * aux_sym_7980 D w ^ (n + 1)) ^ m) ∈ O := by
  have := aux_sym_7755 k Ω
  obtain ⟨aux_sym_574, aux_sym_4002⟩ := aux_sym_53 aux_sym_7649 h_step_24963.fg aux_sym_8463
  obtain ⟨aux_sym_6867, aux_sym_7538⟩ := aux_sym_53 aux_sym_7649 aux_sym_10732.fg aux_sym_8248
  have aux_sym_3336 := (aux_sym_9735 aux_sym_7649 h_step_24963 aux_sym_4002).1
  have aux_sym_7167 := (aux_sym_9735 aux_sym_7649 aux_sym_10732 aux_sym_7538).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R aux_sym_10732.fg aux_sym_3431 L _ ι P
  have aux_sym_3939 := AuxNs15.trans h_step_24963.fg fL
  obtain ⟨E, aux_sym_9634⟩ := aux_sym_53 aux_sym_7649 fL (tb κ y aux_sym_10732.tb)
  obtain ⟨aux_sym_8582, aux_sym_9992⟩ := aux_sym_53 aux_sym_7649 aux_sym_3939 (alg_hom_lem_93 h_step_24963.tb aux_sym_9634.tb)
  obtain ⟨D₁, f₁⟩ := aux_sym_53 aux_sym_7649 aux_sym_3939 (alg_hom_lem_93 aux_sym_8463 (tb κ w aux_sym_8248))
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w aux_sym_6867 h_step_24963.fg aux_sym_8463 aux_sym_7538 aux_sym_3431 O i₀ hd n L ι P
  have e := aux_sym_9828 (fun _ => AlgHom.id Ω R) a φ p β (aux_sym_7980 D₀ u) (aux_sym_7980 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_step_27837 => ?_
  obtain ⟨aux_sym_8177, -, ⟨ϖ, un⟩, -, le, -⟩ := aux_sym_1466 k L aux_sym_3939 _ O' _ _ h_step_27837.1
  obtain ⟨x, hx, q⟩ := good aux_sym_8582 aux_sym_9992 O' aux_sym_8177 ϖ un
  have hb := le_of_ring_hom_comap_lem_2 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_step_27837.2 0]
    simp) hβ
  have aux_sym_3389 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((aux_lt_lem_574 _ _).trans_le hb)
  have hx1 : O'.valuation (aux_sym_7980 D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(aux_sym_9735 aux_sym_7649 aux_sym_9992 f₁).2 x, aux_sym_7739 rel h_step_24963 aux_sym_9634 aux_sym_9992, aux_sym_9569 aux_sym_10732 ι aux_sym_9634, map_mul, map_pow, map_mul] at q
  rw [aux_sym_9828, aux_iff_lem_249 _ (mul_ne_zero (pow_ne_zero _ aux_sym_3389) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 aux_sym_3336)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 aux_sym_7167)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact aux_sym_23 (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem aux_decl_23 {O : ValuationSubring R} {u : κ → R} {i : κ} (h : aux_sym_2744 k O u i) (e : τ ≃ κ) : aux_sym_2744 k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end aux_sym_7646.K.aux_sym_1994

namespace aux_sym_7646.K
open aux_sym_1994

theorem aux_lem_14765 : AuxStruct310 → auxDef_8777 → algHomSumProdDef → derivationRingHomAlgHomDef_20 → AuxNs385 := by
  intro o aux_sym_4919 dg aux_sym_572 Ω R _ _ _ _ _ _ d r q t z D y μ fg tb aux_sym_4243 ge aux_sym_6407 aux_sym_8675
  classical
  have := aux_sym_7755 aux_sym_7787 Ω
  obtain ⟨ν, aux_sym_4960, n1, aux_sym_6544⟩ := aux_sym_4919 Ω R d r q t z D y μ fg tb aux_sym_4243 ge aux_sym_6407 aux_sym_8675
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.aux_sym_4358 Ω R _ _ t z D ν fg tb aux_sym_4243 ge aux_sym_4960
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb aux_sym_4243 ge aux_sym_6407 aux_sym_8675 l r' b ψ
  obtain ⟨D₀, f₀⟩ := aux_sym_53 o.aux_sym_7649 fg tb
  have aux_sym_3939 := AuxNs15.trans fg aux_sym_4243.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, aux_sym_2744 aux_sym_7787 O u i → ¬ Over Ω O →
      ∀ s, auxDef_3532 aux_sym_7787 Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        algHomDef_37 aux_sym_7787 ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          aux_sym_6738 D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), aux_sym_2744 aux_sym_7787 O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, aux_sym_6589⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((alg_hom_lem_93 tb aux_sym_4243.tb).cardinalMk_eq aux_sym_6589.1)
    obtain ⟨u, w, i₀, hd, hd₀, h_step_23182, aux_sym_8248⟩ := (o.aux_sym_4855 aux_sym_7787 Ω R aux_sym_3939 _ _ t _ O _ tb (aux_decl_23 aux_sym_6589 e)).resolve_left no
    obtain ⟨β, -, aux_sym_3389, eβ⟩ := aux_ne_zero_lem_662 b (O.comap (algebraMap Ω R))
    obtain ⟨aux_sym_574, aux_sym_4002⟩ := aux_sym_53 o.aux_sym_7649 fg hd₀.1
    obtain ⟨aux_sym_6867, aux_sym_7538⟩ := aux_sym_53 o.aux_sym_7649 aux_sym_4243.fg aux_sym_8248
    have aux_sym_3336 := (map_ne_zero (algebraMap Ω R)).2 (aux_sym_9735 o.aux_sym_7649 f₀ aux_sym_4002).1
    have aux_sym_7167 := (aux_sym_9735 o.aux_sym_7649 aux_sym_4243 aux_sym_7538).1
    have aux_sym_8407 := (map_ne_zero (algebraMap Ω R)).2 aux_sym_3389
    have p0 := (map_ne_zero (algebraMap Ω R)).2 h_step_23182.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (aux_sym_7980 D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.aux_sym_1466 aux_sym_7787 R aux_sym_3939 _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := aux_sym_6827 o.aux_sym_7649 o.aux_sym_1466 o.rel o.pow aux_sym_572 f₀ aux_sym_4243 ge hd hd₀.1 aux_sym_8248 P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← aux_iff_lem_249 _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ aux_sym_6713 hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, aux_sym_6713 O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R aux_sym_4243.fg (Fin (s + 1))
  let _ : Algebra aux_sym_7787 L := ((algebraMap Ω L).comp (algebraMap aux_sym_7787 Ω)).toAlgebra
  have : IsScalarTower aux_sym_7787 Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have aux_sym_3824 := o.aux_sym_7975 Ω R aux_sym_4243.fg _ z D aux_sym_4243 μ
    obtain ⟨U, hU⟩ := (aux_sym_3824 (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), aux_sym_1905 D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, aux_sym_1905 D μ m (fun _ => 1) (ψ j) := fun j O aux_sym_8177 => n1 O aux_sym_8177 ▸ hψ j O aux_sym_8177
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((aux_sym_3824 _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, h_step_55982, -⟩ := o.pow.2 Ω R aux_sym_4243.fg ge L _ ι P
  obtain ⟨aux_sym_8582, aux_sym_9992⟩ := aux_sym_53 o.aux_sym_7649 (AuxNs15.trans fg fL) (alg_hom_lem_93 tb (h_step_55982 _ z aux_sym_4243.tb))
  have mem := hb' m s L ι P a aux_sym_8582 aux_sym_9992 (fun O' aux_sym_8177 h1 h2 => by
    have := aux_sym_8177.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : AuxNs2909 O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good aux_sym_8582 aux_sym_9992 O' aux_sym_8177 ϖ un
    rw [aux_sym_6544 _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (aux_sym_2116 le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.aux_sym_1466 aux_sym_7787 R aux_sym_3939 _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have aux_sym_7167 : aux_sym_7980 D z = 1 := by
    rw [aux_sym_7980, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (aux_sym_4243.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [aux_sym_7167] using mem⟩

end aux_sym_7646.K
