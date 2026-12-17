import Proofs.Complex.ComplexCard

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7725
open aux_sym_6671 aux_sym_6671.aux_sym_3199 aux_sym_6671.aux_sym_3199.W Matrix Module aux_sym_6671.L Filter
open aux_sym_6671.Lie (Sub)

variable {n c₀ : ℕ} {L : MatrixSumStruct n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem aux_sym_3670 (aux_sym_1372 : matrixSubmoduleSubgroupDef) {J} (aux_sym_5952 : J ∈ aux_sym_8060 L) {U : ℕ → aux_sym_10453 n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, AuxNs5403 (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, AuxNs882 L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [AuxNs882, not_exists, not_forall] at h
  choose x x1 aux_sym_9368 aux_sym_9616 using h
  have hβ := fun k => (d k).aux_sym_3790.1
  have z : ∀ k, β k ≠ 0 := fun k z => aux_sym_9616 k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := aux_sym_299 hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (aux_lem_13452 (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact aux_sym_9616 k fun i => aux_sym_2354 hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 aux_sym_9222 using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => aux_lem_13066 (S := {z ∈ (d k).Z | aux_sym_9732 c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [aux_sym_9732, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [aux_eq_zero_lem_1359]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = aux_sym_3999 q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => aux_sym_3999 q fun k => (d k).ρ (Pi.single p 1), fun y => (sum_eq_of_matrix_complex_lem_32 q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => aux_sym_3999 q fun k => (γ k).1.1, map_one (aux_sym_3999 q)⟩, fun _ _ => map_mul (aux_sym_3999 q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => aux_sym_3999 q fun k => (γ k).1.2, map_one (aux_sym_3999 q)⟩, fun _ _ => map_mul (aux_sym_3999 q) _ _⟩)
  refine one_mul (u q x i) ▸ aux_decl_25 (hs := IsLocalRing.residue_surjective) aux_sym_1372 aux_sym_5952 hQ ht (c₀ := c₀) ⟨aux_sym_212 hs (d · |>.Z),
    aux_sym_212 hs (d · |>.𝔢), aux_sym_212 hs (d · |>.𝔰), fun χ => aux_sym_3999 q fun k => (d k).e χ, ρ, g.range, ⟨⟨aux_lem_20786 hq (d · |>.aux_sym_8108.aux_sym_9323.1),
      aux_lem_20786 hq (d · |>.aux_sym_8108.aux_sym_9323.2.1), aux_lem_20786 hq (d · |>.aux_sym_8108.aux_sym_9323.2.2.1), (aux_le_lem_10689 (d · |>.aux_sym_8108.aux_sym_9323.2.2.2)).trans aux_lem_4063.ge⟩,
      ?_, ?_, (aux_surjective_lem_60 hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (matrixDef_318 _) (one_smul K _)).mpr <| iff_of_matrix_complex_lem_11.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, aux_sym_212 hs 𝔱,
      aux_le_lem_10689 t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show aux_decl_482 _ (fun γ : g.range => γ.1.2.1) (ρ '' aux_sym_212 hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [aux_lem_4063, aux_lem_4063]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(aux_iff_lem_1327 hq).2 (p.mono fun k => (d k).aux_sym_8108.aux_sym_1126.1 _), (aux_iff_lem_1327 hq).2 (p.mono fun k => (d k).aux_sym_8108.aux_sym_1126.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).aux_sym_8108.int m)).choice
    rw [← (aux_lem_68 hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (aux_sym_9732 c₀) (complex_eq_lem_526 q (f · i))).mpr ?_⟩)
    exact (poly_aeval_eq_of_ring_hom_lem_2 (aux_sym_3999 q) (fun k => ad L ℂ (f k i)) (aux_decl_54 c₀)).trans ((congrArg (aux_sym_3999 q) (funext fun k =>
      (poly_aeval_eq_of_ring_hom_lem_2 (Pi.evalRingHom (fun _ => aux_sym_5046 n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [aux_lem_4063, aux_lem_4063, aux_iff_lem_1327 hq, aux_iff_lem_1327 hq]
    exact fun p => p.mono fun k => (d k).aux_sym_8108.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((aux_iff_lem_1327 hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [aux_lem_4063]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (aux_sym_9222 k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (sum_eq_of_matrix_complex_lem_32 q c _).trans (((iff_of_matrix_complex_lem_6 hq).2 e).trans (complex_eq_lem_526 q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => aux_sym_9131 (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (aux_sym_9261 L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := aux_sym_1025.1 (complex_eq_lem_314 q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (aux_lem_13452.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (AuxStruct101 _) (one_smul K _)).mpr <| aux_lem_13452.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).aux_sym_3790.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, iff_of_matrix_complex_lem_6 hq] at e
    exact (aux_lem_68 hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (aux_lem_13452.1 h).elim fun j r => iff_of_matrix_complex_lem_11.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.aux_sym_1028, complex_eq_lem_623, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, iff_of_matrix_complex_lem_6 hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => aux_sym_9131 (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, trace_eq_of_matrix_complex_lem] at this
    obtain ⟨j, r⟩ := aux_sym_1025.1 (this (iff_of_matrix_complex_lem_11.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact iff_of_matrix_complex_lem_11.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨iff_of_matrix_complex_lem_11.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      iff_of_matrix_complex_lem_11.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change aux_sym_3999 q _ *ᵥ _ ∈ _ ∧ (_ → aux_sym_3999 q _ *ᵥ _ ∈ _) ∧ aux_sym_3999 q _ * _ = ρ (aux_sym_3999 q _ *ᵥ _) * aux_sym_3999 q _
    rw [eq_of_matrix_complex_lem_102, hρ, hρ, aux_lem_4063, aux_lem_4229 hq, aux_lem_4229 hq, aux_lem_4229 hq, ← map_mul, ← map_mul, iff_of_matrix_complex_lem_6 hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := aux_decl_279 (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, aux_sym_3999 q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, aux_sym_3999 q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, h_step_38355⟩ := (iff_of_matrix_complex_lem_11 (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at h_step_38355
    have k : ∀ X, (1 - aux_sym_3999 q E) * aux_sym_3999 q X * aux_sym_3999 q E = aux_sym_3999 q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, iff_of_matrix_complex_lem_11.2 ⟨0, by simpa using h_step_38355⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := iff_of_matrix_complex_lem_11.1 l
    rw [k]
    refine (iff_of_matrix_complex_lem_14 z).2 fun j' => ?_
    filter_upwards [p, l, h_step_38355, (iff_of_matrix_complex_lem_6 hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), aux_sym_4951 (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ aux_sym_10448 (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ aux_sym_10448 (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((iff_of_matrix_complex_lem_14 z).1 ((congrArg (AuxNs1704 _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((iff_of_matrix_complex_lem_14 z).1
        ((congrArg (AuxNs1704 _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l h_step_38355 aux_sym_2758 a i j₁
    have := s k _ _ _ h_step_38355 aux_sym_2758 (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact complex_eq_lem_314 q x a ▸ aux_sym_1025.2 ((aux_lem_13452.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using aux_sym_9368 k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem complex_exists_lem_12 (aux_sym_1372 : matrixSubmoduleSubgroupDef) (aux_sym_5952 : (aux_sym_8060 L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), AuxNs5403 d →
    AuxNs882 L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (aux_sym_3670 (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    aux_sym_1372 aux_sym_5952.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).aux_sym_3790.1) (intCast_mem _ _)

theorem AuxNs488.mono {F G : ℕ → ℕ} (h : AuxNs488 F) (l : F ≤ G) : AuxNs488 G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 aux_sym_5952 =>
  (h n L ι c₀ R b h1 h2 h3 h4 aux_sym_5952).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem aux_lem_5802 (aux_sym_1372 : matrixSubmoduleSubgroupDef) (v2 : aux_sym_4729.K.aux_sym_5670) {F : ℕ → ℕ} (lF : id ≤ F) (aux_sym_3724 : auxDef_11151 F) : AuxNs488 (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 aux_sym_5952 => by
  obtain ⟨c, h⟩ := complex_exists_lem_12 (ι := ι) (c₀ := c₀) aux_sym_1372 aux_sym_5952
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (aux_sym_3724 n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => aux_iff_lem_767.2 ((aux_iff_lem_767.1 m).aux_sym_303
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := aux_iff_lem_767.1 m
      exact h O β U _ s x p q i) β d.aux_sym_3790.1 _ (aux_iff_lem_767.2 ⟨U, d, fun _ z _ => aux_sym_1801 _ (aux_lem_29540 s) z t, x, p, q, i, rfl⟩)
theorem aux_sym_966 (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem aux_sym_10752 (aux_sym_1372 : matrixSubmoduleSubgroupDef) (v2 : aux_sym_4729.K.aux_sym_5670) {F : ℕ → ℕ} (g : AuxStruct114 F) (aux_sym_3724 : auxDef_11151 F) : AuxNs488 (aux_sym_8270 F) :=
  have lF : id ≤ F := (aux_sym_966 9).trans g.le
  (aux_lem_5802 aux_sym_1372 v2 lF aux_sym_3724).mono fun R => ((aux_sym_966 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end aux_sym_4729.aux_sym_7725
