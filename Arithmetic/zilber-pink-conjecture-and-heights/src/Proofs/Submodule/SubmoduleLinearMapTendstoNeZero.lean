import Proofs.Submodule.SubmoduleLinearMapRingHomDefs

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule Filter Topology

theorem lead {A : Type} {𝓕 : Filter A} {r : ℕ} {τ γ : A → Fin r → ℝ} {γ₀ : Fin r → ℝ} {k : Fin r}
    (h1 : Tendsto (τ · k) 𝓕 atTop) (h2 : ∀ i, k < i → Tendsto (fun p => τ p k - τ p i) 𝓕 atTop)
    (h3 : ∀ i, Tendsto (γ · i) 𝓕 (𝓝 (γ₀ i))) (h4 : ∀ i < k, ∀ᶠ p in 𝓕, γ p i = 0) (h5 : 0 < γ₀ k) :
    Tendsto (fun p => ∑ i, (Real.exp (τ p i) - 1) * γ p i) 𝓕 atTop := by
  have e := Real.tendsto_exp_neg_atTop_nhds_zero
  have := tendsto_finset_sum (x := 𝓕) (f := fun i p => (Real.exp (-(τ p k - τ p i)) - Real.exp (-τ p k)) * γ p i)
    (a := fun i => if i = k then γ₀ k else 0) Finset.univ fun i _ => by
      rcases lt_trichotomy i k with h | rfl | h
      · rw [if_neg h.ne]
        exact tendsto_const_nhds.congr' ((h4 i h).mono fun p q => by simp [q])
      · simpa using ((e.comp h1).const_sub 1).mul (h3 i)
      · simpa [h.ne'] using ((e.comp (h2 i h)).sub (e.comp h1)).mul (h3 i)
  refine ((Real.tendsto_exp_atTop.comp h1).atTop_mul_pos (by simpa using h5) this).congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
  simp

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
namespace AuxNs188
variable (M : AuxNs188 κ θ ex X p T)
include M

theorem shift (F : aux_sym_6424 W) (D : Dual κ W) {s : Finset ℤ} (s0 : 0 ∈ s) {ψ : ℤ → ℝ} (p0 : ψ 0 = 0)
    (add : ∀ b ∈ s, ∀ c ∈ s, b + c ∈ s → ψ (b + c) = ψ b + ψ c) (hy : y ∈ X)
    (hs : ∀ b, ∀ x ∈ aux_sym_8744 W (θ y) b, x ≠ 0 → b ∈ s) : ∃ x ∈ X, (∃ v : ℤ → G, x = ∑ b ∈ s, Real.exp (-ψ b) • v b ∧
      ∀ b, v b ∈ aux_sym_8744 W (θ y) b ∧ aux_sym_6353 κ (θ y) (v b) (v b) ≤ aux_sym_6353 κ (θ y) y y) ∧
    (∀ q : G →ₗ[ℝ] G, (∀ x, q (θ y x) = θ y (q x)) → (∀ b, ∀ x ∈ W b, q x ∈ W b) → q y ∈ W 0 → q x = q y) ∧
    ∃ g : G →ₗ[ℝ] G, y = g x ∧ ∀ b, ∀ v ∈ aux_sym_8744 W (θ x) b, g v = Real.exp (ψ b) • v := by
  have P := M.aux_sym_7325 y hy
  obtain ⟨H, -, h⟩ := aux_sym_1508 P.toAuxStruct67 F D (R := s) hs ψ add fun b m n => by
    have := add b m _ n (by simpa using s0)
    rw [add_neg_cancel, p0] at this
    linarith
  obtain ⟨π, h1, h2, h3, h4⟩ := aux_decl_481 P.toAuxStruct67 F D hs
  have e : ∀ b, ∀ x ∈ aux_sym_8744 W (θ y) b, ex (-H) x = Real.exp (-ψ b) • x := fun b x m =>
    M.aux_sym_7358 _ _ _ (by rw [neg_lie, h b x m, neg_smul])
  have e1 : ex (-H) y = ∑ b ∈ s, Real.exp (-ψ b) • π b y :=
    (congrArg _ (h2 y).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => e b _ (h3 b y).1))
  refine ⟨_, M.mem (-H) y hy, ⟨_, e1, fun b => h3 b y⟩, fun q a1 a2 a3 => ?_, ex H, (M.inv _ _).symm, fun b v m => ?_⟩
  · have k := h4 q fun b x m => ⟨a2 _ _ m.1, mem_comap.2 (a1 x ▸ a2 _ _ m.2)⟩
    have aux_sym_5270 : q y ∈ aux_sym_8744 W (θ y) 0 := ⟨a3, mem_comap.2 (by rwa [← a1, P.fix])⟩
    simp [e1, k, h1 _ 0 _ aux_sym_5270, s0, p0]
  · have k := M.aux_lem_14757 (aux_lem_9835 P.toAuxStruct67 F D h) m
    have aux_sym_5336 := M.inv (-H) v
    rw [M.inv] at k
    rw [neg_neg, e b _ k] at aux_sym_5336
    nth_rw 2 [← aux_sym_5336]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem aux_sym_288 {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : aux_sym_9152 ρ φ₁) (F : aux_sym_6424 W) (D : Dual κ W) (h : ∀ b, aux_sym_3464 ρ (W b))
    (hy : y ∈ X) : ∃ (r : ℕ) (e : Fin r → G) (b : Fin r → ℤ), p y r e ∧ Or (θ y) y e ∧ aux_sym_2504 e (θ y ∘ e) ∧ StrictAnti b ∧
      (∀ i, 0 < b i ∧ e i ≠ 0 ∧ e i ∈ aux_sym_8744 W (θ y) (b i)) ∧ y - ∑ i, (e i + θ y (e i)) ∈ aux_sym_8744 W (θ y) 0 ∧
      ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j ∉ t, i < j) →
        (∀ z ∈ W 0, AuxNs3073 z (ev (aux_sym_2504.aux_sym_179 e (θ y ∘ e) t) 2)) ∧ aux_sym_3464 ρ (ev (aux_sym_2504.aux_sym_179 e (θ y ∘ e) t) 2) := by
  have P := M.aux_sym_7325 y hy
  obtain ⟨H, a1, a2, -⟩ := aux_eq_lem_5215 P.toAuxStruct67 F D
  obtain ⟨r, e, l, aux_sym_5420, aux_sym_7933, aux_sym_9551, O, rfl⟩ := P.spec H a1
  have E := O.aux_sym_53 P.toAuxStruct67 (M.wt y hy r e aux_sym_9551)
  choose b hb _ using fun i => F.aux_sym_377 a2 (aux_sym_7933 i).2 (O.aux_sym_7598 l i)
  refine ⟨r, e, b, aux_sym_9551, O, E, fun i j k => ?_, fun i => ⟨?_, (aux_sym_7933 i).2, aux_lem_4982 P.toAuxStruct67 F a2 a1 (hb i ▸ O.aux_sym_7598 l i)⟩,
    aux_lem_4982 P.toAuxStruct67 F a2 a1 ?_, fun t => R.aux_decl_323 F h E (fun i => (aux_sym_7933 i).1) aux_sym_5420 a2⟩
  · exact Int.cast_lt (R := ℝ).1 (by linarith [aux_sym_5420 k, hb i, hb j])
  · exact Int.cast_pos (R := ℝ).1 (by linarith [(aux_sym_7933 i).1, hb i])
  · rw [aux_sym_2504.sum_eq_lem_572 (m := 0) (by simpa [-lie_sub] using O.aux_sym_284 P)]
    simp

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, AuxNs3073 u S) (aux_sym_9307 : AuxNs3073 z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * aux_sym_6353 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ aux_sym_6353 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → aux_sym_6353 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → aux_sym_6353 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub aux_sym_9307 red

theorem aux_sym_807 : ∃ (a : Option ι → ℤ) (ψ : G → ℤ → ℝ) (x : G → G), ∃ x₀ ∈ X, aux_sym_6424 (aux_sym_1473 bs a) ∧ Dual κ (aux_sym_1473 bs a) ∧
    Tendsto x 𝒰 (𝓝[X] x₀) ∧ a none = 0 ∧
    (∀ y, ψ y 0 = 0 ∧ ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, b + c ∈ Set.range a → ψ y (b + c) = ψ y b + ψ y c) ∧
    (∀ b ∈ Set.range a, ∀ c ∈ Set.range a, c < b → Tendsto (fun y => ψ y b - ψ y c) (𝒰 : Filter G) atTop) ∧
    (∀ᶠ y in (𝒰 : Filter G), x y - z ∈ S ∧ ∃ g : G →ₗ[ℝ] G, y = g (x y) ∧
      ∀ b, ∀ v ∈ aux_sym_8744 (aux_sym_1473 bs a) (θ (x y)) b, g v = Real.exp (ψ y b) • v) ∧
    ∀ y ∈ X, y - z ∈ S → ∀ (r : ℕ) (b : Fin r → ℤ) (v : Fin r → G), StrictAnti b →
      (∀ i, 0 < b i ∧ v i ∈ aux_sym_8744 (aux_sym_1473 bs a) (θ y) (b i)) → y - ∑ i, (v i + θ y (v i)) ∈ aux_sym_8744 (aux_sym_1473 bs a) (θ y) 0 → ∀ i, v i ∈ S := by
  classical
  obtain ⟨a, ψ, C, C0, a0, lo, val, add, aux_sym_3399⟩ := tendsto_eventually_eq_zero_lem 𝒰 χ h0 (red.mono fun y h => h.2.2.1.1)
  obtain ⟨F, D, f1, f2⟩ := aux_lem_5231 (bs := bs) c0 h0 a0 val (red.mono fun y h => ⟨(M.aux_sym_7325 y h.1).toAuxStruct67, h.2.2.1⟩)
  have h_step_35075 : ∀ y, y - z ∈ S → ∀ x ∈ S, θ y x ∈ S := fun y h x m => by
    have : AuxNs3073 y S := fun x m => by simpa using add_mem (sub _ h x m) (aux_sym_9307 x m)
    exact M.aux_sym_5344 y x ▸ add_mem m (smul_mem _ _ (this _ (this x m)))
  obtain ⟨y₁, m1, aux_sym_1112, -⟩ := red.exists
  obtain ⟨q, q0, aux_sym_1323⟩ := rel (M.aux_sym_7325 y₁ m1).toAuxStruct67 (h_step_35075 y₁ aux_sym_1112)
  replace aux_sym_1323 := fun y (h : y ∈ X) k => aux_sym_1323 _ (M.aux_sym_7325 y h).toAuxStruct67 (h_step_35075 y k)
  have aux_sym_6386 : ∀ y, y - z ∈ S ↔ q y = q z := fun y => by rw [← q0, map_sub, sub_eq_zero]
  have aux_sym_1492 := f1 q (red.mono fun y h x => (aux_sym_1323 y h.1 h.2.1 x).2)
  have aux_sym_4257 := f2 (q z) (red.mono fun y h => by rw [← (aux_sym_6386 y).1 h.2.1, ← (aux_sym_1323 y h.1 h.2.1 y).1, (M.aux_sym_7325 y h.1).fix])
  have nu : ∀ y ∈ X, aux_sym_6353 κ (θ y) y y = aux_sym_6353 κ (θ y₁) y₁ y₁ := fun y h => (M.lt ⊤ fun y _ v => ⟨v, trivial, by simp⟩).2
    (fun y => aux_sym_6353 κ (θ y) y y = aux_sym_6353 κ (θ y₁) y₁ y₁) (fun x _ Z _ k => (M.aux_lem_10059 Z x x x).trans k) y₁ m1 y h rfl
  have ms : ∀ {b}, b ∈ Finset.univ.image a ↔ b ∈ Set.range a := by simp
  choose! x x1 aux_sym_9368 aux_sym_9616 aux_sym_647 using fun y (h : y ∈ X) => M.shift F D (ms.2 ⟨none, a0⟩) (add y).1
    (fun b m c n k => (add y).2 b (ms.1 m) c (ms.1 n) (ms.1 k)) h fun b v m n => ms.2 (ne_zero_of_linear_map_lem_3 (M.aux_sym_7325 y h).toAuxStruct67 F D b v m n)
  have aux_sym_1403 : ∀ᶠ y in (𝒰 : Filter G), ∀ i j, a i ≤ a j → ψ y (a i) ≤ ψ y (a j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h => h.eq_or_lt.elim
      (fun e => .of_forall fun y => e ▸ le_rfl) fun e =>
        ((aux_sym_3399 _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ e).eventually_ge_atTop 0).mono fun _ => sub_nonneg.1
  have aux_sym_2926 : ∀ i, ∃ l, Tendsto (fun y => bs.repr (x y) i) (𝒰 : Filter G) (𝓝 l) := fun i => by
    refine ((isCompact_closedBall (0 : ℝ) (∑ b ∈ Finset.univ.image a, √(C' * aux_sym_6353 κ (θ y₁) y₁ y₁ * C))).ultrafilter_le_nhds'
      (𝒰.map fun y => bs.repr (x y) i) (Ultrafilter.mem_map.2 ?_)).imp fun _ => And.right
    refine (red.and (lo.and aux_sym_1403)).mono fun y ⟨h, l1, aux_sym_1247⟩ => mem_closedBall_zero_iff.2 ?_
    obtain ⟨v, e, aux_sym_6589⟩ := aux_sym_9368 y h.1
    simp only []
    rw [e, map_sum, Finsupp.finset_sum_apply]
    refine norm_sum_le_of_le _ fun b m => Real.abs_le_sqrt ?_
    obtain ⟨j, rfl⟩ := ms.1 m
    have := h.2.2.2 _ (C * Real.exp (ψ y (a j)) ^ 2) _ (by positivity) ((aux_sym_6589 (a j)).2.trans_eq (nu y h.1)) (fun k n =>
      aux_eq_zero_lem_374 F D (aux_sym_6589 _).1 (lt_of_not_ge fun u => n.not_ge ((l1 (some k)).trans (by
        have := (h.2.2.1.1 (some k)).le
        have := aux_sym_1247 _ _ u
        gcongr))) (aux_mem_lem_2727 k)) i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Real.exp_neg, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  choose l hl using aux_sym_2926
  have lim : Tendsto x 𝒰 (𝓝 (∑ i, l i • bs i)) := by
    simpa only [bs.sum_repr] using tendsto_finset_sum Finset.univ fun i _ => (hl i).smul_const (bs i)
  have aux_sym_8863 := red.mono fun y h => x1 y h.1
  refine ⟨a, ψ, x, _, M.cl.mem_of_tendsto lim aux_sym_8863, F, D, tendsto_nhdsWithin_iff.2 ⟨lim, aux_sym_8863⟩, a0, add, aux_sym_3399,
    red.mono fun y h => ⟨(aux_sym_6386 _).2 ((aux_sym_9616 y h.1 q (fun v => (aux_sym_1323 y h.1 h.2.1 v).1) aux_sym_1492 ((aux_sym_6386 y).1 h.2.1 ▸ aux_sym_4257)).trans
      ((aux_sym_6386 y).1 h.2.1)), aux_sym_647 y h.1⟩, fun y h k r b v aux_sym_5420 aux_sym_6589 h0 i => (q0 _).1 ?_⟩
  have P := M.aux_sym_7325 y h
  refine aux_lem_3755 P.toAuxStruct67 F D P.fix (fun v => (aux_sym_1323 y h k v).1) aux_sym_1492 ((aux_sym_6386 y).1 k ▸ aux_sym_4257) (s := Finset.univ)
    (b := fun o : Option (Fin r ⊕ Fin r) => o.elim 0 (Sum.elim b fun i => -b i))
    (v := fun o => o.elim (y - ∑ i, (v i + θ y (v i))) (Sum.elim v fun i => θ y (v i))) ?_
    (by simp [Fintype.sum_option, Finset.sum_add_distrib]) (Finset.mem_univ (some (Sum.inl i))) (aux_sym_6589 i).1.ne' ?_
  · rintro (_ | j | j)
    exacts [h0, (aux_sym_6589 j).2, aux_mem_lem_1747 P.toAuxStruct67 (aux_sym_6589 j).2]
  · rintro (_ | j | j) - n
    exacts [(aux_sym_6589 i).1.ne, fun e => n (aux_sym_5420.injective e ▸ rfl), ((neg_lt_zero.2 (aux_sym_6589 j).1).trans (aux_sym_6589 i).1).ne]

variable [T2Space G]
theorem aux_decl_21 {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : aux_sym_9152 ρ φ₁) (aux_sym_8663 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      AuxNs2322 (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∀ k, aux_sym_3464 ρ (U k)) ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ AuxNs195 κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ AuxNs195 κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ aux_sym_6353 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, aux_sym_3399, aux_sym_1319, aux_sym_4527⟩ := M.aux_sym_807 bs 𝒰 c0 h0 sub aux_sym_9307 red
  have P := M.aux_sym_7325 x₀ m0
  obtain ⟨r, e, b, aux_sym_9551, O, E, aux_sym_5420, hb, e0, id⟩ := M.aux_sym_288 R F D (fun b φ v m => aux_iff_lem_1007.2 fun i n =>
    aux_iff_lem_1007.1 m i fun k => n (aux_sym_8663 φ v i k)) m0
  obtain ⟨l1, aux_sym_1247⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (aux_sym_1319.mono fun _ => And.left)
  have aux_sym_5370 := aux_sym_4527 x₀ m0 z0 r b e aux_sym_5420 (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have aux_sym_9805 := fun k => O.aux_sym_9805 P E (σ k)
  have aux_sym_1403 : Monotone fun k => ev (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have aux_sym_1384 : ∀ k i, e i ∈ ev (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [aux_lem_16614, O.eq_of_finset_lem_243, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨aux_lem_16614.2 (aux_sym_9805 k).top, sum_mem fun i _ => aux_sym_5370 i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  obtain ⟨B, hB⟩ := M.aux_decl_173 m0 (aux_sym_9805 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, aux_sym_9805 r, fun P => E.aux_sym_9019 _, aux_sym_1403, ?_, rfl, fun k => (id k).2, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      eventually_nhds_mem_of_linear_map_lem P two_pos ((aux_sym_9805 (k + 1)).aux_sym_303 P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [aux_lem_16614, aux_sym_2504.aux_sym_179, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, aux_sym_1384] at n
    exact n.false
  · simpa [t0.ne'] using sum_mem_lem_37 (N := fun _ : Unit => t • N) (fun _ => (aux_sym_9805 (k + 1)).up P (aux_sym_9805 r) (aux_sym_1403 h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, aux_sym_9222⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ aux_sym_1473 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ aux_sym_1473 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, aux_sym_6438⟩ := ((lim.eventually ((M.lt _ fun y h => aux_sym_5282 (M.aux_sym_7325 y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨aux_sym_6438, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have aux_sym_5026 : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨ne_zero_of_linear_map_lem_3 P.toAuxStruct67 F D _ _ (hb i).2.2 (hb i).2.1,
    ne_zero_of_linear_map_lem_3 P.toAuxStruct67 F D _ _ (aux_mem_lem_1747 P.toAuxStruct67 (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have aux_sym_8421 : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [aux_sym_9222, t1.eventually aux_sym_1319] with q h1 h2 k i n
    refine ⟨M.aux_sym_5353 _ _ ((id k).1 _ h1.1) _ ((aux_sym_1384 k i).2 n), aux_sym_4527 _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) aux_sym_5420
      (fun i => ⟨(hb i).1, M.aux_lem_14757 (F.aux_sym_5353 h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.aux_eq_lem_2422] using M.aux_lem_14757 (F.aux_sym_5353 h1.1) e0
  have aux_sym_9739 := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (aux_sym_3399 _ (aux_sym_5026 _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (aux_sym_3399 _ (aux_sym_5026 _).1 _ (aux_sym_5026 i).1 (aux_sym_5420 h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => aux_sym_8421.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.aux_sym_8114, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [aux_sym_9222, aux_sym_8421, aux_sym_9739, t1.eventually aux_sym_1319, t1.eventually (l1.eventually hO), t1.eventually aux_sym_1247]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 aux_sym_10106
  have k := M.aux_sym_8472 q.2 _ _ _ (M.aux_sym_1110 x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) aux_sym_9551 fun i => Real.exp_pos _)
  refine ⟨_, h5, aux_sym_10106, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.aux_lem_14757 (F.aux_sym_5353 h1.1) e0)
  have u1 := fun i => g2 _ _ (M.aux_lem_14757 (F.aux_sym_5353 h1.1) (hb i).2.2)
  have aux_sym_8753 := fun i => g2 _ _ (M.aux_lem_14757 (F.aux_sym_5353 h1.1) (aux_mem_lem_1747 P.toAuxStruct67 (hb i).2.2))
  have aux_sym_9748 : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (aux_sym_5026 i).1 _ (aux_sym_5026 i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, aux_sym_8753, aux_sym_9748, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end AuxNs188

theorem AuxNs2322.aux_sym_187 {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} {E w h : G} (P : AuxNs5672 κ θ y p) (T : AuxNs2322 θ y E w)
    (e : h = (2 : ℝ)⁻¹ • w)
    (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) :
    θ h = -h ∧ ⁅h, ⁅h, ⁅h, y⁆⁆⁆ = ⁅h, y⁆ ∧ (∀ v, ⁅h, v⁆ = v ↔ v ∈ ev w 2) ∧
      ∀ v : G, ⁅h, ⁅h, ⁅h, (4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v⁆⁆ - ((4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v)⁆ = 0 := by
  subst e
  refine ⟨by rw [map_smul, T.aux_sym_191 P, smul_neg], ?_, fun v => by rw [aux_lem_16614, smul_lie, inv_smul_eq_iff₀ two_ne_zero],
    fun v => f (LinearMap.ker (ad ((2 : ℝ)⁻¹ • w) * (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w) - 1) *
      ((4 : ℝ) • (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w)) - 1))) (fun c x a b => ?_) trivial⟩
  · have := T.mid
    rw [lie_sub, sub_eq_zero] at this
    simp only [smul_lie, lie_smul, this, lie_add, T.top, P.aux_eq_lem_9289 (T.aux_sym_191 P) T.top]
    module
  · simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, smul_lie, lie_smul, lie_sub, b]
    linear_combination (norm := module) a • (8 : ℝ)⁻¹ • x

end aux_sym_6671.N.A
