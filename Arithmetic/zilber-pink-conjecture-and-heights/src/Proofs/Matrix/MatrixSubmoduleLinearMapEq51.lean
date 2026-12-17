import Proofs.Polynomial.PolyMatrixTrace17
import Proofs.Matrix.MatrixTraceRingHom4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_8546
open Matrix Finset aux_sym_6671.AuxNs5964 aux_sym_6671.L aux_sym_6671.aux_sym_3199.A Complex
open aux_sym_2902 (aux_sym_3505 aux_sym_3452 aux_sym_297)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : MatrixSumStruct n} {L' : MatrixSumStruct m}
theorem of_linear_map_lem_17 {a b : aux_sym_3583 n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (aux_decl_782 fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem aux_sym_1870 (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : aux_sym_3583 n R) = 0 := _root_.funext fun _ => map_zero φ
theorem aux_lem_289 (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * aux_sym_7848 R α = aux_sym_7848 R α * ad L R t) :
    ad L' R' (τ ∘ t') * aux_sym_7848 R' α = aux_sym_7848 R' α * ad L R' (τ ∘ t) := by
  rw [← aux_decl_282, ← aux_decl_282, ← show (aux_sym_7848 R α).map τ = aux_sym_7848 R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def auxDef_7493 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171) σ U α y y' (l : ℕ) [Fact l.Prime] (g : aux_sym_5046 D.n ℚ_[l]) (g' : aux_sym_5046 D'.n ℚ_[l]),
  aux_sym_3505 D D' U α y y' → aux_sym_7326 C y σ g → aux_sym_7326 C' y' σ g' → ∀ a ∈ aux_sym_251 l U, g *ᵥ a ∈ aux_sym_251 l U ∧ g' *ᵥ aux_sym_7848 _ α *ᵥ a = aux_sym_7848 _ α *ᵥ g *ᵥ a
theorem aux_sym_8784 (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_2902.aux_sym_67) (k : aux_sym_2902.K) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (aux_sym_2096 : aux_sym_2902.auxDef_9101) (pc : aux_sym_2902.aux_sym_5976) : auxDef_7493 := by
  rintro D D' C C' σ U α y y' l _ g g' aux_sym_1168 ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, aux_sym_9551, aux_sym_6129, co⟩ := pc D D' C C'
  obtain ⟨G, aux_sym_8744⟩ := (aux_sym_2096 D D' E e aux_sym_9551).1 U α
  have c := aux_sym_2902.aux_sym_6501.of_ring_hom_complex_lem_28 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 co ((aux_sym_6129 σ _ _ fun N => aux_sym_3452 e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((aux_sym_2096 D D' E e aux_sym_9551).2.2 _ _ G aux_sym_8744).2.2 _ _).2 aux_sym_1168)
  have T : aux_sym_9411 (fun N => aux_sym_3452 e (u N) (u' N)) (aux_sym_3452 e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [aux_sym_3452] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [aux_sym_3452]
    · simp [aux_sym_3452]
    · simpa [aux_sym_3452] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ aux_sym_297 e a a' = aux_sym_297 e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [aux_sym_297]
  have bp : ∀ a a', aux_sym_3452 e g g' *ᵥ aux_sym_297 e a a' = aux_sym_297 e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [aux_sym_3452, aux_sym_297, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ aux_sym_7848 _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (aux_sym_8744 _).1 (aux_sym_4674.1 (T.aux_sym_1814 c (aux_sym_297 e a (aux_sym_7848 _ α *ᵥ a)) (aux_sym_4674.2 fun φ =>
      (aux_sym_8744 _).2 ⟨_, aux_sym_4674.1 h φ, by rw [pp, aux_eq_lem_13155]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨aux_sym_4674.2 fun φ => (q φ).1, of_linear_map_lem_17 fun φ => (q φ).2.trans (aux_eq_lem_13155 φ α _).symm⟩
def auxDef_13247 (S : aux_sym_10109) : Prop := auxDef_3532 S fun D x k _ _ P => D.aux_sym_3590 x → AuxNs14 x (aux_sym_284 (S.C D) k x P)
theorem aux_sym_3069 (aux_sym_6360 : auxDef_13449) (t1 : auxDef_10135) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (fin : auxDef_5734) (aux_sym_1573 : AuxNs5964.auxDef_1748) (aux_sym_9828 : aux_sym_2902.auxDef_11408) (en : Top.auxDef_407) (ln : auxDef_7493) {S : aux_sym_10109}
    (rc : auxDef_1261 S) : auxDef_13247 S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, aux_sym_4565, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, aux_sym_10120, aux_sym_1945, hU⟩, s1⟩ := aux_sym_9828 D
  have X := c.1
  have X' := aux_sym_4565.mem x X
  have e0 : ad D'.L ℝ (aux_sym_4062 α *ᵥ x + z) * aux_sym_7848 ℝ α = aux_sym_7848 ℝ α * ad D.L ℝ x := by
    rw [aux_sym_5935, Matrix.add_mul, show ad D'.L ℝ z * aux_sym_7848 ℝ α = 0 from aux_sym_4565.aux_sym_5619.1, add_zero, eq_of_matrix_lem_476 aux_sym_4565.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, aux_sym_4565.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := aux_sym_10757 X (aux_lem_32166 X).2.2 (aux_lem_29013 c.2)
  obtain ⟨h_step_6848, mt', -⟩ := aux_sym_10757 X' (U := D'.aux_decl_364 z ⊔ (D.aux_decl_364 x).map α.mulVecLin) (by
    rw [aux_eq_lem_6613, aux_lem_7492, add_comm]
    exact Submodule.add_mem_sup (aux_iff_lem_1676.2 fun _ h => h.2) ⟨x, (aux_lem_32166 X).2.2, rfl⟩) (aux_le_lem_7581 (aux_lem_29013 aux_sym_4565.aux_sym_5619.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine aux_iff_lem_1823.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [aux_iff_lem_1823.1 (aux_lem_29013 c.2 p) b q, mulVec_zero])) (sInf_le ⟨aux_lem_24617, aux_lem_33201.2 fun φ => aux_iff_lem_1823.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [aux_eq_lem_10312, ← aux_eq_lem_3564, mulVecLin_apply, ← eq_of_matrix_lem_481, mulVec_mulVec, aux_sym_4565.aux_sym_5619.1, zero_mulVec, aux_sym_1870, neg_zero])⟩))
  generalize aux_sym_4062 α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ aux_sym_8218 (α *ᵥ a) = aux_sym_4062 α *ᵥ ad D.L ℝ x *ᵥ aux_sym_8218 a := fun a => by
    rw [← eq_of_matrix_lem_481, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (aux_sym_1573 D' (S.C D')).2 _ (aux_lem_11769 mt')
  obtain ⟨H1, H2⟩ := aux_sym_4244 (aux_lem_11769 mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (aux_lem_11769 mt'))
  have cm : D.aux_sym_5619 U ≤ D.aux_sym_5619 (D.aux_decl_364 x) := fun a p => ((s1 x X).1 a).2 ((aux_sym_1945 a).1 p x X)
  have aux_sym_7769 : ∀ a, ∃ u ∈ U, ∃ c ∈ D.aux_sym_5619 U, u + c = a := fun a => Submodule.mem_sup.1 (aux_sym_10120.sup_eq_top.ge trivial)
  have aux_sym_6612 : ∀ σ : aux_sym_5908, ad D'.L ℂ (σ ∘ (I • aux_sym_135 x')) * aux_sym_7848 ℂ α = aux_sym_7848 ℂ α * ad D.L ℂ (σ ∘ (I • aux_sym_135 x)) := fun σ => aux_lem_289 (σ : ℂ →+* ℂ) (by
    rw [aux_sym_8511, aux_sym_8511, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (aux_lem_289 ofRealHom e0))
  have up : ∀ t' ∈ aux_sym_13 (D'.aux_decl_364 x'), ∃ t ∈ aux_sym_13 (D.aux_decl_364 x), ad D'.L ℂ t' * aux_sym_7848 ℂ α = aux_sym_7848 ℂ α * ad D.L ℂ t := fun t' q => by
    rw [aux_sym_1716 mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, aux_sym_1716 mt ▸ Submodule.subset_span ⟨σ, rfl⟩, aux_sym_6612 σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [aux_eq_zero_lem_1359]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := q
      exact ⟨a + b, add_mem a1 aux_sym_8407, by rw [aux_sym_5935, aux_sym_5935, Matrix.add_mul, Matrix.mul_add, a2, aux_sym_6691]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [aux_sym_8511, aux_sym_8511, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have aux_sym_6806 : ∀ w, aux_sym_7848 ℂ α *ᵥ w = 0 → w ∈ aux_sym_13 (D.aux_sym_5619 U) := fun w q => aux_lem_3956.2 fun φ => (aux_sym_1945 _).2 (aux_sym_4565.ker _ (by rw [← aux_eq_lem_13155, q, aux_sym_1870]))
  have r1 : ∀ {σ g Y g' Y'}, aux_sym_9917 (S.C D) x σ g Y → aux_sym_9917 (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * aux_sym_7848 ℂ α = aux_sym_7848 ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ aux_sym_13 (D.aux_sym_5619 (D.aux_sym_5619 U)) := fun {σ g Y g' Y'} r r' => by
    have aux_sym_5336 : ∀ a ∈ D.aux_sym_5619 U, ad D.L _ Y *ᵥ aux_sym_2124 _ a = 0 := fun a p => (aux_sym_92 aux_sym_6360 P r.2).aux_decl_178 (r.1.aux_sym_35 t1 a (cm p))
    refine ⟨aux_lem_289 P.j (aux_eq_lem_1576 fun a => ?_), mem_of_ring_hom_complex_lem_11 _ (aux_sym_4674.2 fun φ => aux_iff_lem_1823.2 fun a p => by
      rw [aux_eq_lem_10312, ← eq_of_linear_map_lem_71, aux_sym_5336 a p, aux_sym_1870, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := aux_sym_7769 a
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_11786, mulVec_add, mulVec_add, mulVec_add, aux_sym_5336 c q, add_zero, eq_of_matrix_lem_36 α c,
      (aux_sym_92 aux_sym_6360 P r'.2).aux_decl_178 (r'.1.aux_sym_35 t1 _ ((((aux_sym_9828 D').2 x' X').1 _).2 ((e1 c).trans (by rw [(aux_sym_1945 c).1 q x X, mulVec_zero])))), add_zero]
    exact ((aux_sym_92 aux_sym_6360 P r.2).int (aux_sym_92 aux_sym_6360 P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have aux_sym_10825 : aux_sym_284 (S.C D) k x P ≤ aux_sym_13 (D.aux_decl_364 x) := both aux_sym_6360 P aux_sym_8421 fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (aux_decl_782 (v := P.j ∘ Y - t) fun φ => aux_eq_zero_lem_300 (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := aux_sym_7769 w
    have n := aux_lem_3956.1 (aux_sym_6806 (ad D.L ℂ (P.j ∘ Y - t) *ᵥ aux_sym_2124 ℂ u) (by
      rw [mulVec_mulVec, aux_sym_6328, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [eq_of_linear_map_lem_71] at n
    rw [mulVec_add, aux_eq_lem_10312 _ c, aux_iff_lem_1823.1 (aux_lem_3956.1 (sub_mem d (aux_lem_27600 (aux_lem_28480 cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 aux_sym_10120.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := aux_sym_7769 (φ ∘ (P.j ∘ Y - t))
    rw [← e, aux_sym_5935, add_mulVec, aux_eq_lem_10312 c', aux_iff_lem_1823.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨aux_sym_10825, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => aux_lem_13223 (L := D'.L) (aux_sym_7848 ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ aux_sym_13 (D.aux_decl_364 x), ∀ t', ad D'.L ℂ t' * aux_sym_7848 ℂ α = aux_sym_7848 ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ aux_sym_7848 ℂ α *ᵥ w i = ω i t • aux_sym_7848 ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ aux_sym_13 (D.aux_decl_364 x), ∀ t', ad D'.L ℂ t' * aux_sym_7848 ℂ α = aux_sym_7848 ℂ α * ad D.L ℂ t →
      (∑ i, ((if aux_sym_7848 ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (complex_eq_zero_lem_23 cm p (aux_sym_6806 _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both aux_sym_6360 P aux_sym_8421 fin h' h fun σ g' Y' g Y r' r q => (key _ (aux_sym_10825 q) _ (r1 r r').1).trans (b q))
  refine (aux_sym_1716 mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (aux_sym_1716 mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (aux_sym_6612 σ)).symm.trans (this (aux_sym_1716 mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end aux_sym_6671.aux_sym_3199.aux_sym_8546
