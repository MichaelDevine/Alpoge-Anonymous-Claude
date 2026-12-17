import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolyMatrixDetMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs3252
open Matrix Complex MvPolynomial Filter Topology aux_sym_9078
open aux_sym_3620 (aux_sym_5576 mvpolyComplexNormDef_13 aux_sym_10302 continuousCardListDef Le)
open aux_sym_9078.N (matrixDef_295)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_9879 {ι : Type} [Fintype ι] (U : Submodule ℂ (ι → ℂ)) : ∃ a : Matrix ι ι ℂ, ∀ x, a *ᵥ x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (LinearMap.id - U.subtype ∘ₗ π), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.symm.subst (motive := (· ∈ U)) (π x).2, fun h => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, h⟩)).symm⟩
theorem aux_sym_205 {α β : Type} {s : Finset α} (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {n : ℕ}
    (k : ∀ Q ⊆ s, (∀ x ∈ Q, ∀ x' ∈ Q, f x = f x') → Q.card ≤ n) : s.card ≤ n * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h n fun y _ => k _ (Finset.filter_subset _ _)
    fun x m x' m' => (Finset.mem_filter.1 m).2.trans (Finset.mem_filter.1 m').2.symm
variable (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_4323 : AuxNs3786.auxDef_8018)
include h_step_3116 aux_sym_4323
theorem aux_sym_369 {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] {c D : ℕ} {K : AuxNs6402.AuxNs2220 c} {L : List (AuxNs6402.aux_sym_6047 κ)} (ok : K.ok (2 * D) L)
    {H : ν → aux_sym_10302 κ} (h : ∀ a, aux_sym_5576 L D (H a)) (z : {x | ∀ a, H a x = 0}.Countable) (P : Finset (κ → ℝ))
    (hP : ∀ x ∈ P, ∀ a, H a x = 0) : P.card ≤ AuxNs6402.aux_sym_8248 (c + 11) (2 * D) := by
  have w := fun a => ((h_step_3116 κ L D 0 _ 0).2.2.1 (h a)).2.2.2
  have cl : IsClosed {x | ∀ a, H a x = 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_eq (((w a).2.2 _ (K.out ok).2.2.1).1 0).continuous continuous_const
  have e : ∀ x, (∑ a, fun x => ‖H a x‖ ^ 2) x = 0 ↔ x ∈ {x | ∀ a, H a x = 0} := fun x => by
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp
  replace hP : ↑P ⊆ {x | ∀ a, H a x = 0} := hP
  generalize {x | ∀ a, H a x = 0} = Z at *
  have k : ∀ Q : Finset (κ → ℝ), ↑Q ⊆ {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p} → Q.card ≤ AuxNs6402.aux_sym_8248 (c + 11) (2 * D) := fun Q hQ => by
    have := aux_sym_4323 c K κ (2 * D) L (∑ a, fun x => ‖H a x‖ ^ 2) ∅ 1 Q ⟨ok, sum_mem fun a _ => (w a).1, le_rfl,
      fun p => ⟨C ((∑ a, fun x => ‖H a x‖ ^ 2) p), (totalDegree_C _).trans_le (Nat.zero_le _), fun x => by
        rw [Finset.piecewise_empty, eval_C]⟩, fun p m => ⟨(e p).2 (hQ m).1, fun _ u => absurd u (Finset.notMem_empty _), fun p' _ =>
          ⟨fun _ _ => by
            rw [Finset.piecewise_empty]
            exact (hQ m).2.mono fun x u v _ i _ => congrFun (u ((e x).1 v)) i, fun u => funext fun i => u i (Finset.notMem_empty i)⟩⟩⟩
    rwa [Real.one_rpow, mul_one, Finset.card_empty, zero_add, Nat.cast_le] at this
  have f : {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p}.Finite := by_contra fun n =>
    let ⟨Q, u, v⟩ := Set.Infinite.exists_subset_card_eq n (AuxNs6402.aux_sym_8248 (c + 11) (2 * D) + 1)
    Nat.not_succ_le_self _ (v.ge.trans (k Q u))
  have := cl.completeSpace_coe
  have := z.to_subtype
  refine k P fun p m => closure_minimal ?_ (f.isClosed.preimage continuous_subtype_val) (dense_iUnion_interior_of_closed
    (fun q : Z => isClosed_singleton (x := q)) (Set.iUnion_of_singleton Z) ⟨p, hP m⟩)
  refine Set.iUnion_subset fun q y u => ?_
  obtain rfl : y = q := interior_subset (s := {q}) u
  rw [mem_interior_iff_mem_nhds, nhds_subtype] at u
  exact ⟨y.2, ((eventually_comap (p := (· = y))).1 u).mono fun x u m => congrArg Subtype.val (u ⟨x, m⟩ rfl)⟩

theorem aux_sym_7565 (l1 : AuxNs382) {g M b₁ b : ℕ} (t : continuousCardListDef g M b₁) (hb : b₁ ≤ b) (hg : g ≤ b) (v : aux_decl_822 g ℝ) (N : ℝ) (U : Submodule ℂ (aux_sym_6119 g M → ℂ))
    (z : {σ ∈ aux_sym_5808 g | aux_sym_387 v (aux_sym_822 σ) = N • aux_sym_822 σ ∧ aux_sym_9136 M σ ∈ U}.Countable) (P : Finset (aux_sym_3628 g))
    (hP : ∀ σ ∈ P, matrixDef_295 σ ∧ aux_sym_387 v (aux_sym_822 σ) = N • aux_sym_822 σ ∧ aux_sym_9136 M σ ∈ U) : P.card ≤ aux_sym_3620.aux_sym_8248 25 (2 * (1 + b + 2 * (b * b))) := by
  classical
  obtain ⟨J, _, _, L, K, τ, s, c1, c2, -, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986⟩ := t
  obtain ⟨a, ha⟩ := aux_lem_9879 U
  have al := AuxNs6402.A.aux_lem_12351.1
  have ok := c2 (J ⊕ aux_sym_6975 g × aux_sym_6975 g) .inl (2 * (1 + b + 2 * (b * b))) (by omega) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hg hg])
  have pl : ∀ f, aux_sym_5576 L b₁ f → aux_sym_5576 (L.map (AuxNs6402.pull (Function.Embedding.inl (β := aux_sym_6975 g × aux_sym_6975 g)))) b₁ fun x => f (x ∘ .inl) := fun f u =>
    ⟨(al J L 0 b₁).2.2.1 _ _ _ u.1, (al J L 0 b₁).2.2.1 _ _ _ u.2⟩
  generalize L.map (AuxNs6402.pull (Function.Embedding.inl (β := aux_sym_6975 g × aux_sym_6975 g))) = L' at ok pl
  obtain ⟨D, hD, d1⟩ : ∃ D, 1 + b + 2 * (b * b) = D ∧ 1 + b₁ ≤ D := ⟨_, rfl, by omega⟩
  rw [hD] at ok ⊢
  have co : ∀ q, aux_sym_5576 L' 1 fun x => (x (.inr q) : ℂ) := fun q => by
    simpa only [eval_X] using (h_step_3116 _ L' 1 0 0 0).2.1 _ ((al _ L' 0 1).2.2.2.2.1 (X (.inr q)) (totalDegree_X _).le)
  have cs := fun D z => (h_step_3116 _ L' D 0 0 0).1 z
  have mu : ∀ {n n' f f'}, aux_sym_5576 L' n f → aux_sym_5576 L' n' f' → n + n' ≤ D → aux_sym_5576 L' D fun x => f x * f' x := fun {n n' f f'} u w le =>
    ((h_step_3116 _ L' (n + n') D _ 0).2.2.1 (((h_step_3116 _ L' n n' f f').2.2.1 u).2.2.1 w)).1 le
  have ad : ∀ {f f'}, aux_sym_5576 L' D f → aux_sym_5576 L' D f' → aux_sym_5576 L' D fun x => f x + f' x := fun {f f'} u => ((h_step_3116 _ L' D 0 f f').2.2.1 u).2.1
  have aux_sym_6786 : ∀ {ι : Type} [Fintype ι] {f : ι → aux_sym_10302 _}, (∀ i, aux_sym_5576 L' D (f i)) → aux_sym_5576 L' D fun x => ∑ i, f i x := fun {ι _ f} u => by
    have := Finset.sum_induction (s := Finset.univ) f (aux_sym_5576 L' D) (fun _ _ => ad) (cs D 0) fun i _ => u i
    rwa [Finset.sum_fn] at this
  have om : ∀ p j, aux_sym_5576 L' b₁ fun x => fromRows (τ (x ∘ .inl)) (1 : aux_sym_3628 g) p j := Sum.rec (fun i j => pl _ (aux_sym_6317 i j)) fun i j => cs _ ((1 : aux_sym_3628 g) i j)
  obtain ⟨H, h1, h2⟩ : ∃ H : (aux_sym_6975 g × Fin g) ⊕ (aux_sym_6975 g × aux_sym_6975 g) ⊕ aux_sym_6119 g M → aux_sym_10302 (J ⊕ aux_sym_6975 g × aux_sym_6975 g), (∀ k, aux_sym_5576 L' D (H k)) ∧ ∀ x,
      (∀ k, H k x = 0) ↔ (of fun i j => x (.inr (i, j))) = aux_sym_822 (τ (x ∘ .inl)) ∧ aux_sym_387 v (of fun i j => x (.inr (i, j))) =
        N • (of fun i j => x (.inr (i, j))) ∧ aux_sym_9136 M (τ (x ∘ .inl)) ∈ U := by
    refine ⟨Sum.elim (fun p x => ∑ q, (x (.inr (p.1, q)) : ℂ) * fromRows (τ (x ∘ .inl)) (1 : aux_sym_3628 g) q p.2 +
        -I * fromRows (τ (x ∘ .inl)) (1 : aux_sym_3628 g) p.1 p.2) (Sum.elim (fun k x => ∑ q, (v k q : ℂ) * x (.inr q) + -(N : ℂ) * x (.inr k))
      fun k x => ∑ i, a k i * (s (x ∘ .inl) * aux_sym_9136 M (τ (x ∘ .inl)) i)), ?_, fun x => ?_⟩
    · rintro (p | k | k)
      exacts [ad (aux_sym_6786 fun q => mu (co _) (om _ _) d1) (mu (cs 1 _) (om _ _) d1),
        ad (aux_sym_6786 fun q => mu (cs b₁ _) (co _) (by omega)) (mu (cs b₁ _) (co _) (by omega)), aux_sym_6786 fun i => mu (cs 1 _) (pl _ (aux_sym_4986 i)) d1]
    rw [Sum.forall, Sum.forall, ← ((l1 g).1 _ (aux_sym_4544 _).1).2.2.2.2, ← U.smul_mem_iff (aux_sym_4544 (x ∘ .inl)).2, ← ha, auxDef_6068, ← Matrix.ext_iff,
      ← Matrix.ext_iff, funext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (and_congr (forall₂_congr fun i j => ?_) Iff.rfl)
    · rw [Sum.elim_inl, neg_mul, add_neg_eq_zero]
      rfl
    · rw [Sum.elim_inr, Sum.elim_inl, neg_mul, add_neg_eq_zero, ← ofReal_inj]
      simp only [aux_sym_387, of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul]
  choose! tt ht using fun p hp => aux_sym_6327 p (hP p hp).1
  have := aux_sym_369 h_step_3116 aux_sym_4323 ok h1 (Set.MapsTo.countable_of_injOn (f := fun x => τ (x ∘ .inl))
    (t := {σ ∈ aux_sym_5808 g | aux_sym_387 v (aux_sym_822 σ) = N • aux_sym_822 σ ∧ aux_sym_9136 M σ ∈ U})
    (fun x u => let ⟨p, q, r⟩ := (h2 x).1 u; ⟨(aux_sym_4544 _).1, by rwa [← p], r⟩) (fun x u y w e => funext (Sum.rec (congrFun (aux_sym_10046 e))
      fun q => congrFun₂ (((h2 x).1 u).1.trans ((congrArg aux_sym_822 e).trans ((h2 y).1 w).1.symm)) q.1 q.2)) z)
    (P.image fun σ => Sum.elim (tt σ) fun q => aux_sym_822 σ q.1 q.2) (Finset.forall_mem_image.2 fun σ m => (h2 _).2 (by
      rw [Sum.elim_comp_inl, ht σ m]
      exact ⟨rfl, (hP σ m).2⟩))
  rwa [Finset.card_image_of_injOn fun p m q m' e => (ht p m).symm.trans ((congrArg τ (funext fun i => congrFun e (.inl i))).trans
    (ht q m')), ← aux_sym_3620.aux_eq_lem_5002] at this
omit h_step_3116 aux_sym_4323

theorem aux_lem_5376 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_10256 : aux_sym_3740) (aux_sym_6849 : aux_sym_11004) : auxDef_10310 := fun h_step_3116 aux_sym_4323 g M b₀ b₁ b N 𝔥 σ G t h0 h1 aux_sym_2767 ad aux_sym_9054 hN U F P hF hP => by
  classical
  have aux_sym_3558 : ∀ x, x ∈ aux_sym_108 𝔥 ↔ aux_sym_7570 𝔥 x := fun x => ⟨fun ⟨u, _, v, w⟩ => ⟨u, ad.2.1, (((l1 g).1 x u).2.2.2.2 _).1 w ▸ v⟩,
    fun u => ⟨u.1, _, u.2.2, (((l1 g).1 x u.1).2.2.2.2 _).2 rfl⟩⟩
  have M0 : 0 < 8 * M ^ 2 := by have := G.aux_sym_233; positivity
  choose π ζ aux_sym_7014 _ aux_sym_619 using G.base.mono
  replace aux_sym_619 : ∀ γ : aux_sym_5458 g, ∀ x ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧ (fun i => (ζ γ i)⁻¹ * aux_sym_9136 M (aux_sym_47 γ.1 x) (π γ i)) = s • aux_sym_9136 M x := fun γ x m =>
    let ⟨s, u, w⟩ := aux_sym_619 γ x m
    ⟨s, fun e => pow_ne_zero _ (((aux_sym_1247 g).2.1 γ).2 x m).1 (by rw [← u, e, zero_pow (by omega)]), funext fun i => by
      rw [w, mul_comm s, mul_assoc, inv_mul_cancel_left₀ fun e => zero_ne_one (α := ℂ) (by rw [← aux_sym_7014 γ i, e, zero_pow M0.ne'])]
      rfl⟩
  choose! γ 𝔨 v aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 using fun x (m : x ∈ P) => show ∃ (γ : aux_sym_5458 g) (𝔨 : Lie g) (v : aux_decl_822 g ℤ), matrixDef_295 (aux_sym_47 γ.1 x) ∧
      (∀ p q, |(v p q : ℝ)| ≤ b * N ^ 2) ∧ (∀ Y, aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) Y = (N : ℝ) • Y ↔ Y ∈ aux_sym_4713 𝔨) ∧ aux_sym_822 (aux_sym_47 γ.1 x) ∈ aux_sym_4713 𝔨 ∧
        aux_sym_47 γ.1 '' aux_sym_179 𝔥 x = aux_sym_179 𝔨 (aux_sym_47 γ.1 x) by
    have a := (aux_sym_3558 x).1 (hP x m).1
    obtain ⟨γ, r⟩ := G.red.1 x a.1
    obtain ⟨u, -, w⟩ := aux_sym_6849 g _ ((aux_sym_1247 g).2.1 γ).1
    obtain ⟨𝔨, c⟩ := u 𝔥
    obtain ⟨-, aux_sym_3055, aux_sym_2416⟩ := w _ _ c
    obtain ⟨n, -, n1, aux_sym_6544, -⟩ := aux_sym_2416 x a.1
    rw [← funext ((aux_sym_1247 g).1 γ.1)] at n n1 aux_sym_6544
    replace n := n ⟨a.1, a.2.1, fun A u => ((aux_sym_2187 g).2.2 𝔥).2.2.1 _ a.2.2 _ ((((aux_sym_2187 g).2.2 𝔥).2.1 A).2 u)⟩
    obtain ⟨v, v1, v2⟩ := aux_sym_2767 𝔨 _ N (G.red.2.1 _ r) n (aux_sym_3055 γ rfl N aux_sym_9054)
    obtain ⟨e1, e2, -⟩ := (aux_sym_10256 g 𝔨 _ n).2.2.2.2.2 N v ⟨aux_sym_9054.1, v2⟩
    exact ⟨γ, 𝔨, v, r, v1, fun Y => ⟨fun e => ((aux_sym_4713 𝔨).smul_mem_iff (Nat.cast_pos.2 aux_sym_9054.1).ne').1 (e ▸ e1 Y), e2 Y⟩, (n1 a).2.2, aux_sym_6544⟩
  have aux_sym_6713 := G.aux_sym_1786.trans h0
  have a : ∀ {n j}, n ≤ b → Le j b n := Le.aux_decl_256
  have aux_sym_10146 : Le 4 b (2 * (1 + b + 2 * (b * b))) :=
    Le.mul Le.aux_sym_373 ((Le.add (j := 1) Le.aux_sym_373 (a le_rfl)).add (Le.mul Le.aux_sym_373 (Le.mul (j := 0) (a le_rfl) (a le_rfl))))
  have aux_sym_10046 : Le (25 + 4) b (aux_sym_3620.aux_sym_8248 25 (2 * (1 + b + 2 * (b * b)))) := fun B => (aux_sym_3620.aux_lem_19385 25 (aux_sym_10146 B)).trans (aux_sym_3620.aux_eq_lem_8616 25 4 b).le
  have ch := aux_sym_7565 h_step_3116 aux_sym_4323 l1 t h1 aux_sym_6713
  generalize aux_sym_3620.aux_sym_8248 25 (2 * (1 + b + 2 * (b * b))) = Δ at aux_sym_10046 ch
  refine (aux_sym_205 (n := Δ) ((Fintype.piFinset fun _ => Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)) ×ˢ Finset.univ ×ˢ
      Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset)
    (fun x => (fun p : _ × _ => v x p.1 p.2, ⇑(π (γ x)), ζ (γ x))) (fun x m => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots M0).2 (aux_sym_7014 _ i))⟩⟩) fun Q hQ hQ' => ?_).trans ?_
  · have := (aux_sym_5555 x m p.1 p.2).trans (show (b : ℝ) * N ^ 2 ≤ b * b ^ 2 by gcongr)
    exact_mod_cast this
  · obtain rfl | ⟨x₀, m₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le _
    have q : ∀ x ∈ Q, x ∈ P ∧ v x = v x₀ ∧ ⇑(π (γ x)) = π (γ x₀) ∧ ζ (γ x) = ζ (γ x₀) := fun x m => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hQ' x m x₀ m₀)
      exact ⟨hQ m, Matrix.ext fun i j => congrFun e1 (i, j), Prod.mk.inj e2⟩
    have aux_sym_2634 := fun x m => aux_sym_619 (γ x) x (hP x (q x m).1).1.1
    have p₀ := (q x₀ m₀).1
    have : Countable (AuxNs196 g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have := ch ((v x₀).map Int.cast) N (U.comap (LinearMap.pi fun i => (ζ (γ x₀) i)⁻¹ • LinearMap.proj (π (γ x₀) i)))
      ((Set.countable_range fun p : aux_sym_5458 g × F => aux_sym_47 (γ x₀).1 (aux_sym_47 p.1.1 p.2.1)).mono fun τ ⟨u1, aux_sym_8753, aux_sym_10939⟩ => by
        obtain ⟨x, w, rfl⟩ := (aux_sym_4183 x₀ p₀).ge ⟨u1, sub_mem ((aux_sym_3657 x₀ p₀ _).1 aux_sym_8753) (aux_sym_9236 x₀ p₀)⟩
        obtain ⟨s, s0, e⟩ := aux_sym_619 (γ x₀) x w.1
        obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := hF x ((aux_sym_3558 x).2 ⟨w.1, ad.2.1, by simpa using add_mem w.2 ((aux_sym_3558 _).1 (hP _ p₀).1).2.2⟩)
          ((U.smul_mem_iff s0).1 (e.subst (motive := (· ∈ U)) aux_sym_10939))
        obtain ⟨δ, -, rfl⟩ := G.base.sep y y2.1 x w.1 h_step_28263
        exact ⟨(δ, ⟨y, aux_sym_2778⟩), rfl⟩) (Q.image fun x => aux_sym_47 (γ x).1 x) (Finset.forall_mem_image.2 fun x m => by
        obtain ⟨u, e1, e2, aux_sym_7858⟩ := q x m
        obtain ⟨s, -, e⟩ := aux_sym_2634 x m
        rw [← e1, ← e2, ← aux_sym_7858]
        exact ⟨aux_sym_5336 x u, (aux_sym_3657 x u _).2 (aux_sym_9236 x u), e.symm.subst (motive := (· ∈ U)) (U.smul_mem s (hP x u).2.1)⟩)
    rwa [Finset.card_image_of_injOn fun x m x' m' e => (hP x (q x m).1).2.2 x' (q x' m').1 (by
      obtain ⟨⟨s, s0, u⟩, s', s1, u'⟩ := And.intro (aux_sym_2634 x m) (aux_sym_2634 x' m')
      rw [(q x m).2.2.1, (q x m).2.2.2, show aux_sym_47 (γ x).1 x = _ from e] at u
      rw [(q x' m').2.2.1, (q x' m').2.2.2, u] at u'
      exact ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul, u', inv_smul_smul₀ s1]⟩)] at this
  have c0 : Fintype.card (aux_sym_6119 g M) ≤ b := by simpa [two_mul] using G.le.2.trans h0
  have c1 : Le 1 b (Fintype.card (aux_sym_6975 g)) := ((a aux_sym_6713).add (a aux_sym_6713)).aux_sym_224 (by simp)
  have c2 : Le 3 b (b * b ^ 2) := (a le_rfl).mul (Le.pow (j := 0) (a le_rfl) Le.aux_sym_373)
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    show (Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)).card = b * b ^ 2 + b * b ^ 2 + 1 by rw [Int.card_Icc]; omega]
  refine aux_sym_3620.up (aux_sym_3620.aux_sym_10407 (G.aux_sym_7269.mono h0) (Le.mono (j := 25 + 4 + 1) (Le.mul aux_sym_10046
    (Le.mono (j := 8) (Le.mul (((c2.add c2).add Le.aux_sym_373).pow ((c1.mul c1).mul (c1.mul c1)).mono) (Le.mul ((a c0).pow (a c0))
      (Le.pow (j := 4) ?_ (a c0))))))))
  exact (Le.mul Le.aux_sym_373 (Le.pow (j := 1) (a (G.le.1.trans h0)) Le.aux_sym_373)).aux_sym_224
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

end aux_sym_4729.B.AuxNs3252
