import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem4
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
import Proofs.Valuation.ValuationDerivationMatrixIff2
set_option autoImplicit false

namespace AuxNs2186.AuxNs6336.C
open Set Submodule IntermediateField aux_sym_9017 AuxNs2186.C AuxNs5267.aux_sym_2504.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem aux_lem_14729 {O : ValuationSubring L} (aux_sym_8177 : aux_sym_10287 F O) (n : ¬ ∀ a, φ a ∈ O) : aux_sym_10287 k (O.comap φ) :=
  have := aux_sym_8177.1
  ⟨(aux_sym_7442.aux_sym_5108 φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ aux_sym_8177.2 c'⟩
theorem aux_sym_4494 (h : aux_sym_929 k μ) : aux_sym_929 F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O aux_sym_8177 q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (aux_lem_14729 φ hc aux_sym_8177 t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef)
include aux_sym_7649 aux_sym_9242 aux_sym_1466 in
theorem mem_of_ring_hom_alg_hom_lem_6 (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_10921 : auxDef_8799) {z' : σ → L} (f : AuxStruct153 z D) (f' : AuxStruct153 z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ aux_sym_6930 D μ m) :
    φ g ∈ aux_sym_6930 D' (pull μ φ) m := subset_span fun O aux_sym_8177 π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (aux_sym_7442.aux_sym_9735 φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 f f' φ (aux_sym_7442.aux_sym_9735 φ cm) aux_sym_8177 un (aux_lem_14729 φ hc aux_sym_8177 t) le_rfl (aux_decl_224 _ _)
      ((((aux_sym_10921 k K f.fg σ z D f).1 μ m).1 g).1 h _ (aux_lem_14729 φ hc aux_sym_8177 t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (aux_sym_1771 : aux_sym_7442.aux_sym_9258) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (ge : AuxNs360 k K)
  (fr : aux_sym_311 F j) (f : AuxStruct153 z D) (f' : AuxStruct153 (j ∘ z) D')
include aux_sym_1771 aux_sym_4751 ge fr f f'
omit [CharZero F] in
theorem aux_decl_184 [IsAlgClosed F] {V : Submodule F L} (aux_sym_3082 : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := aux_sym_7755 k F
  obtain ⟨-, -, ex⟩ := aux_sym_4751.1 k F L K j f.fg ge fr
  have cm := (aux_sym_1771 k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have aux_sym_1850 : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have aux_sym_10768 : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have aux_sym_4711 : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    aux_sym_7442.aux_decl_209 j U (fun c n => (aux_sym_7442.aux_decl_416 c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact aux_sym_7442.aux_decl_76 j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := aux_sym_3082
  obtain ⟨r, p, n, q⟩ := den S
  have := aux_sym_4711 ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← aux_sym_1850 s w, ← map_mul]
    exact aux_sym_10768 s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine aux_sym_4711 _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include aux_sym_7649 aux_sym_9242 aux_sym_1466
theorem aux_decl_44 (eta : aux_sym_9017.auxDef_8522) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : aux_sym_1905 D' μ' m (fun _ => 1) (j a)) :
    aux_sym_1905 D μ m (fun _ => 1) a := fun h_step_47882 aux_sym_8177 π pu => by
  obtain ⟨-, li, -⟩ := aux_sym_4751.1 k F L K j f.fg ge fr
  rcases aux_sym_9242 k K f.fg σ z D f h_step_47882 aux_sym_8177 with t | ⟨u, i, aux_sym_3308, un⟩
  · exact all t m0 _
  have tb := (aux_sym_1771 k F L K j σ u aux_sym_3308.1).1 fr
  obtain ⟨O, aux_sym_9003, aux_sym_5214, o⟩ := aux_sym_7442.lift li aux_sym_8177.2 aux_sym_3308 un tb
  obtain rfl : O.comap (j : K →+* L) = h_step_47882 := ValuationSubring.ext _ _ fun b => ⟨o b, aux_sym_9003 b⟩
  obtain ⟨h_step_41795, -, ⟨ϖ, aux_sym_835⟩, -⟩ := aux_sym_1466 F L f'.fg σ O _ i aux_sym_5214
  have h1 := swap (j : K →+* L) aux_sym_835 pu (h O h_step_41795 ϖ aux_sym_835)
  rw [hμ O (aux_sym_4826 _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, aux_sym_3184, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := aux_sym_7649 F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, aux_sym_4369⟩ := (aux_sym_4978 k K f.fg σ (O.comap (j : K →+* L)) u i aux_sym_3308).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := aux_sym_7442.aux_lem_316 aux_sym_9003 fr.1 _ _ mm top aux_sym_4369
  have l1 := aux_sym_7442.aux_sym_4428 eta aux_sym_5214 f₂ all et' aux_sym_3184
  have e : aux_sym_7980 D' (j ∘ u) = j (aux_sym_7980 D u) := aux_sym_7442.aux_sym_9735 (j : K →+* L) ((aux_sym_1771 k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((aux_sym_7649 k K f.fg σ u aux_sym_3308.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (aux_sym_1466 k K f.fg σ (O.comap (j : K →+* L)) u i aux_sym_3308).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / aux_sym_7980 D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem aux_decl_21 (eta : aux_sym_9017.auxDef_8522) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_10921 : auxDef_8799) (m0 : 0 < m) (hf : aux_sym_929 k μ) {g : L}
    (h : g ∈ aux_sym_6930 D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' aux_sym_6930 D μ m) := by
  have h_step_46396 := aux_sym_7755 F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := aux_sym_4751.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have h_step_33983 : aux_sym_311 (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (aux_sym_7649 _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((aux_sym_1771 F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := mem_of_ring_hom_alg_hom_lem_6 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 aux_sym_10921 f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((aux_sym_1771 F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (aux_sym_10921 _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine aux_sym_7442.aux_decl_16 (aux_sym_4751.1 F _ L' L j' f'.fg (aux_sym_4751.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (aux_decl_184 aux_sym_1771 aux_sym_4751 ge h_step_33983 f f''
    (r.2.1 (aux_sym_4494 _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (aux_decl_44 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_1771 aux_sym_4751 ge h_step_33983 f f'' eta aux_sym_4978 m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := mem_of_ring_hom_alg_hom_lem_6 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 aux_sym_10921 f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end AuxNs2186.AuxNs6336.C

open aux_sym_9017 AuxNs2186.C in
theorem AuxNs2186.AuxNs6336.C.aux_sym_3605 (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_9394 : aux_sym_9017.cardDef_144) (eta : aux_sym_9017.auxDef_8522)
    (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_4751 : aux_sym_9017.auxDef_5391) : AuxNs2186.C.auxDef_5469 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have aux_sym_1771 : aux_sym_7442.aux_sym_9258 := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => AuxNs572.aux_decl_19 r.1 r.2 t, fun _ _ d d' => AuxNs572.aux_sym_158 j t d.dual d'.dual⟩
  have cF := aux_sym_7755 k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (aux_sym_1771 k F L K j σ z f.tb).2 D D' f f'
  have r := (aux_sym_10921 k K f.fg σ z D f).1
  have r' := (aux_sym_10921 F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w aux_sym_6643 p hb =>
    ⟨fun i => aux_decl_44 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_1771 aux_sym_4751 ge fr f f' eta aux_sym_4978 aux_sym_6643 (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O aux_sym_8177 π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O aux_sym_8177 π _ => ?_)
        ((aux_sym_8860 k F L K j ge fr σ z D D' 0 f f').le (aux_iff_lem_279.2 fun O aux_sym_8177 => (aux_sym_7164 aux_sym_8177.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact aux_iff_lem_279.1 q O aux_sym_8177
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O aux_sym_8177 π u.1
    · exact aux_decl_21 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_1771 aux_sym_4751 ge fr f f' eta aux_sym_4978 aux_sym_9394 aux_sym_10921 m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact mem_of_ring_hom_alg_hom_lem_6 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 aux_sym_10921 f f' (j : K →+* L) hc cm h
  have aux_sym_9735 := aux_sym_7442.aux_sym_9735 (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ aux_sym_9735 t un.2.1 g _
  have d := aux_lem_14729 _ hc aux_sym_8177 t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := aux_sym_9404 D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 f f' _ aux_sym_9735 aux_sym_8177 un d ((aux_decl_224 _ _).trans_eq (ceilDiv_one m).symm) (aux_decl_224 _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact aux_decl_348 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_9394 f f' _ aux_sym_9735 aux_sym_8177 un d s0 (p O) aux_sym_6643 q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O aux_sym_8177 π un)
