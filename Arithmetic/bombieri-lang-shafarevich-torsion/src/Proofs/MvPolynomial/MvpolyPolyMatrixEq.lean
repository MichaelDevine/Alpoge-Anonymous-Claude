import Proofs.IntermediateField.IntermediateFieldValuationMvpoly8
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_10004.AuxNs3998
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372 aux_sym_349 aux_sym_9734 Over)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_3446 AuxNs283)
noncomputable section
variable {ι τ : Type}

theorem aux_eq_lem_4908 {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : AuxStruct101 k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem of_subfield_lem {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : AuxNs2883 k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem eval_le_of_mvpoly_ring_hom_lem {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem eventually_sum_eq_of_finset_lem_2 {K : Type} [Field K] (s : Finset τ) (a : τ → Germ auxDef_11078 K) :
    ∀ᶠ n in auxDef_11078, aux_sym_5381 (∑ i ∈ s, a i) n = ∑ i ∈ s, aux_sym_5381 (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using aux_eq_zero_lem_498
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, eventually_eq_lem_37 (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem eventually_eq_of_matrix_lem {K : Type} [Field K] (g : Matrix ι ι (Germ auxDef_11078 K)) (z : ι → Germ auxDef_11078 K) :
    ∀ᶠ n in auxDef_11078, aux_sym_317 n (g *ᵥ z) = g.map (aux_sym_5381 · n) *ᵥ aux_sym_317 n z := by
  filter_upwards [eventually_all.2 fun i => eventually_sum_eq_of_finset_lem_2 Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_eq_lem_26 (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem det_of_matrix_lem_7 {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ auxDef_11078 K)} (h : g.det ≠ 0) :
    ∀ᶠ n in auxDef_11078, (g.map (aux_sym_5381 · n)).det ≠ 0 := by
  refine (eventually_lem_14 (p := fun n x => x ≠ 0 → g.map (aux_sym_5381 · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | aux_sym_3129
  · exact (aux_eq_zero_lem_498 (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [aux_ne_zero_lem_1108 fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, aux_sym_3129, z⟩), eventually_eq_of_matrix_lem g y] with n a b _ using b ▸ a
theorem aux_lem_9495 {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, AuxNs283 F (g *ᵥ y) = g *ᵥ AuxNs283 G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have aux_sym_5336 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have aux_sym_5555 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, aux_sym_5336]; simp only [aeval_X]
  rw [← aux_sym_5336]
  exact _root_.funext fun i => (aux_sym_5555 L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (aux_sym_5555 k y _).symm.trans ((congrFun (h y) i).trans (congrFun (aux_sym_5336 k y G) i).symm)))

theorem eventually_eval_le_of_mvpoly_lem {D : ℕ → ℕ} {w : ℕ → ℝ} (p : AuxNs11 D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ aux_sym_106 D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in auxDef_11078,
      e * aux_decl_372 (aux_sym_317 n z) ≤ aux_decl_372 (aux_sym_317 n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (aux_sym_10583.aux_sym_10840 (aux_sym_5381 0 n))).trans_le (by simpa using aux_sym_10583.aux_le_lem_7207 _)⟩
  obtain ⟨M, q, aux_sym_1323, aux_sym_1492⟩ := AuxNs.aux_lem_346 G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := aux_lem_25038 p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (aux_iff_lem_1119 p).1 (hρ _)
  have aux_sym_4257 : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (aux_sym_1492 l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at aux_sym_4257 ⊢
  obtain ⟨l₀, aux_sym_7933⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) aux_sym_7933 (by simp [aux_sym_4257, s])
  obtain ⟨B, hB⟩ := aux_sym_43.eventually_le_lem_47 z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : aux_sym_9734 O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : aux_sym_9734 O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have aux_sym_3389 : 0 < aux_sym_9734 O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 aux_sym_7933)).trans_le (aux_le_lem_2220 O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos aux_sym_3389 M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [aux_sym_4257]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (eval_le_of_mvpoly_ring_hom_lem O ρ (aux_sym_1323 l i) (fun α s => aux_le_lem_2220 O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => aux_le_lem_2220 O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (aux_le_lem_2220 O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, aux_ne_zero_lem_1108 (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), aux_ne_zero_lem_1108 u0,
    eventually_all.2 fun i : ι' × ι => eventually_eq_lem_26 (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := aux_lem_4824 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg aux_decl_372 (_root_.funext r)).trans (aux_sym_10583.aux_eq_lem_14068 x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ aux_decl_372 (aux_sym_317 n u) + _; linarith))

theorem AuxStruct249.top {δ n : ℕ} (d : AuxStruct249 δ n) {g : Matrix (Fin 3) (Fin 3) aux_sym_7787} (h : g.det ≠ 0) : ∃ z u : Fin 3 → aux_sym_7787,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < aux_decl_372 z ∧ aux_decl_372 u ≤ aux_decl_372 z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) aux_sym_7787, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.aux_sym_8494 ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := (Finset.range b).exists_max_image (fun j => aux_decl_372 ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at aux_sym_7167 aux_sym_4350
  have k : ∀ v : Fin 3 → aux_sym_7787, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (aux_sym_4350 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt aux_sym_7167).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (aux_sym_10583.aux_sym_10840 0).trans_le (aux_sym_10583.aux_le_lem_7207 _)
    · exact (aux_sym_10583.aux_eq_lem_2850 _ c0).trans_le (aux_sym_4350 a lt)
  · exact aux_sym_4350 _ s

theorem aux_lem_5131 : auxDef_11421 := fun δ S f hf => by
  refine ⟨S.aux_lem_14576, fun ⟨g, G, aux_sym_6713, hG, h_step_49723, e⟩ => ?_⟩
  haveI := of_subfield_lem S.aux_lem_14576
  choose G₀ h₀ using fun i => aux_eq_lem_4908 (h_step_49723 i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.auxDef_206 Q) := ⟨_, rfl⟩
  have h_step_18614 : γ.det ≠ 0 := fun s => aux_sym_6713 ((algebraMap S.auxDef_206 Q).injective
    (((algebraMap S.auxDef_206 Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (aux_sym_5381 · n))
  obtain ⟨Z, aux_sym_5944⟩ := eventually_eq_lem_3 z
  obtain ⟨c, hc⟩ := eventually_eval_le_of_mvpoly_lem S.aux_lem_33195 ((algebraMap S.auxDef_206 Q).comp S.aux_decl_203.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.aux_decl_203.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.aux_sym_8135 (S.aux_decl_203.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := aux_lem_9495 e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.auxDef_206 Q).comp S.aux_decl_203.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.auxDef_206 Q).comp S.aux_decl_203.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in auxDef_11078, False := by
    filter_upwards [hc, aux_sym_5944, det_of_matrix_lem_7 h_step_18614, eventually_eq_of_matrix_lem γ Z, eventually_eq_of_matrix_lem γ W, hf.2, aux_lem_13779 c, S.aux_lem_33195,
      eventually_all.2 fun i => S.eventually_aeval_eq_of_mvpoly_lem_6 (γ *ᵥ Z) (f.F i)] with n aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 aux_sym_7089 aux_sym_4226 aux_sym_3940 h_step_40029 aux_sym_1136
    have aux_sym_5336 : γ.map (aux_sym_5381 · n) *ᵥ aux_sym_317 n W = γ.map (aux_sym_5381 · n) *ᵥ u n := by
      rw [← aux_sym_7089, ← k, a3 n aux_sym_5404, ← aux_sym_6691, ← aux_sym_9087]
      exact _root_.funext fun i => (aux_sym_1136 i).trans (by rw [aux_sym_4226, eval_map]; rfl)
    rw [aux_sym_6691, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 aux_sym_5404.isUnit) aux_sym_5336] at aux_sym_8407
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 h_step_40029.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have aux_sym_6643 := zero_le_one.trans h_step_40029.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (aux_sym_10583.aux_le_lem_7207 (z n))
    linarith [a1 n aux_sym_5404, a2 n aux_sym_5404]
  exact this.exists.elim fun _ => id

end
end aux_sym_10004.AuxNs3998
