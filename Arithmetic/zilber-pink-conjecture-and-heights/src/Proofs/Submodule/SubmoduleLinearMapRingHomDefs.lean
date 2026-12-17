import Proofs.Submodule.SubmoduleLinearMapFinsetEq3

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure aux_sym_9152 {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  aux_sym_1252 : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def aux_sym_3464 {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem i_sup_mem_of_submodule_lem {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace aux_sym_9152
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : aux_sym_9152 ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem aux_sym_205 : AuxNs2220 (aux_sym_3464 ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => i_sup_mem_of_submodule_lem _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => aux_iff_lem_1823.2 fun s m => ?_,
    fun S a φ => i_sup_mem_of_submodule_lem _ fun s => i_sup_mem_of_submodule_lem _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, aux_iff_lem_1823.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ aux_sym_7708 S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem aux_sym_9828 (h : ∀ b, aux_sym_3464 ρ (W b)) (s : AuxNs4126 W H) : AuxNs4126 W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.aux_sym_1252,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem aux_sym_7358 (F : aux_sym_6424 W) (s : AuxNs4126 W (ρ φ₁ H)) (c : ℝ) : aux_sym_3464 ρ (ev (ρ φ₁ H) c) := fun φ x m => aux_lem_16614.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.aux_sym_377 s n (aux_lem_16614.1 m)
  rw [← R.r2, aux_lem_16614.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem aux_decl_323 [FiniteDimensional ℝ G] (F : aux_sym_6424 W) (h : ∀ b, aux_sym_3464 ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : aux_sym_2504 e f) {l : Fin r → ℝ}
    (aux_sym_7933 : ∀ i, 0 < l i) (aux_sym_5420 : StrictAnti l) (s : AuxNs4126 W (aux_sym_2504.aux_decl_381 e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, AuxNs3073 z (ev (aux_sym_2504.aux_sym_179 e f t) 2)) ∧ aux_sym_3464 ρ (ev (aux_sym_2504.aux_sym_179 e f t) 2) := by
  have st : ∀ z ∈ W 0, AuxNs3073 z (ev (aux_sym_2504.aux_sym_179 e f t) 2) := fun z => E.aux_sym_472 aux_sym_7933 (fun i a j b => aux_sym_5420 (up i a j b))
    (fun i => F.aux_sym_5353 (F.aux_sym_6643 s (E.aux_eq_zero_lem_284 l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.aux_sym_377 s n k
      exact_mod_cast (q 0).1 m
  have s' := R.aux_sym_9828 h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.aux_sym_138 aux_sym_7933 aux_sym_5420 (R.aux_sym_205.map u h1) (fun c => by
    convert R.aux_sym_7358 F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, aux_lem_16614, aux_lem_16614, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.aux_sym_6643 s (lie_self _))) (st _ (F.aux_sym_6643 s' (lie_self _))) ▸ this⟩
end aux_sym_9152

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def aux_sym_10140 (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => aux_sym_6353 κ θ ⁅aux_sym_2217 y N, u⁆ u, fun a b => by
  simp only [aux_sym_2217, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [aux_sym_2217, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem aux_mem_lem_2333 (h : N ∈ AuxNs195 κ θ y w a) (h' : N' ∈ AuxNs195 κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ AuxNs195 κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ aux_sym_10140 κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem sum_mem_lem_37 {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ AuxNs195 κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ AuxNs195 κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ aux_sym_10140 κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((aux_sym_10140 κ θ y u).map_smul _ _).symm⟩
theorem aux_mem_lem_248 (C : AuxStruct67 κ θ) (a0 : 0 ≤ a) (h : N ∈ AuxNs195 κ θ y w a) : N ∈ AuxNs195 κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.aux_sym_4426 u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure AuxNs188 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  aux_sym_7325 : ∀ y ∈ X, AuxNs5672 κ (θ y) y (p y)
  aux_sym_5344 : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅aux_sym_260 e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  aux_sym_1110 : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  aux_sym_7358 : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  aux_sym_5353 : ∀ Z S, AuxNs3073 Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  aux_sym_8472 : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace AuxNs188
variable (M : AuxNs188 κ θ ex X p T)
include M
theorem aux_eq_lem_2422 (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.aux_sym_5344, map_add, map_smul, M.lie]
theorem aux_lem_10059 (Z y u v : G) : aux_sym_6353 κ (θ (ex Z y)) (ex Z u) (ex Z v) = aux_sym_6353 κ (θ y) u v := by
  rw [AuxStruct67.aux_sym_1750, AuxStruct67.aux_sym_1750, M.aux_eq_lem_2422, M.iso]
theorem aux_sym_8114 (v : G) : ex 0 v = v := by simpa using M.aux_sym_7358 0 0 v (by simp)
theorem aux_lem_14757 (st : ∀ b, AuxNs3073 Z (W b)) {b : ℤ} {x : G} (h : x ∈ aux_sym_8744 W (θ y) b) : ex Z x ∈ aux_sym_8744 W (θ (ex Z y)) b :=
  ⟨M.aux_sym_5353 _ _ (st _) _ h.1, mem_comap.2 (M.aux_eq_lem_2422 Z y x ▸ M.aux_sym_5353 _ _ (st _) _ h.2)⟩
end AuxNs188

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem continuous_of_linear_map_lem (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem of_linear_map_lem_3 {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (AuxNs195 κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * aux_sym_6353 κ θ u u ≤ aux_sym_10140 κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem eventually_nhds_mem_of_linear_map_lem {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : AuxNs5672 κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ AuxNs195 κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ AuxNs195 κ θ y w 0 := by
  have : Continuous fun N' => 16 * (aux_sym_6353 κ θ (N' - N) (N' - N) * aux_sym_6353 κ θ y y) :=
    continuous_const.mul (((continuous_of_linear_map_lem _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact aux_mem_lem_248 P.toAuxStruct67 (half_pos c0).le (aux_mem_lem_2331 P c0 h m d)

namespace AuxNs188
variable (M : AuxNs188 κ θ ex X p T) (hy : y ∈ X) (aux_sym_1065 : AuxNs2322 (θ y) y E w)
include M hy aux_sym_1065
theorem aux_decl_194 (st : AuxNs3073 Z (ev w 2)) (h : N ∈ AuxNs195 κ (θ y) y w 0) : ex Z N ∈ AuxNs195 κ (θ y) y w 0 := by
  have P := M.aux_sym_7325 y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.aux_sym_5353 _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ AuxNs195 κ (θ y) y w c → ex Z N ∈ AuxNs195 κ (θ y) y w 0 := fun N c c0 h => by
    have aux_sym_1771 : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ AuxNs195 κ (θ y) y w 0} := ⟨of_linear_map_lem_3.preimage aux_sym_1771, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := aux_sym_1065.aux_decl_300 P ht fun u m => by
        obtain ⟨v, q⟩ := aux_sym_1065.aux_sym_4775 P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((aux_sym_1771.tendsto t).eventually (eventually_nhds_mem_of_linear_map_lem P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.aux_sym_8114] using aux_mem_lem_248 P.toAuxStruct67 c0.le h⟩).ge (Set.mem_univ 1)
  have aux_sym_1771 : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact of_linear_map_lem_3.mem_of_tendsto (b := 𝓝[>] 0) ((aux_sym_1771.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (aux_mem_lem_2333 h (aux_sym_1065.aux_sym_303 P) q.le))

theorem aux_decl_173 (F : aux_sym_6424 W) (D : Dual κ W) (st : ∀ z ∈ W 0, AuxNs3073 z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ AuxNs195 κ (θ y) y w 0,
    ∃ y', T N x y' ∧ aux_sym_6353 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.aux_sym_7325 y hy
  refine ⟨2 * aux_sym_6353 κ (θ y) (y - θ y E) (y - θ y E) + 2 * aux_sym_6353 κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => aux_sym_5282 (M.aux_sym_7325 y h) F D).2 (fun x => ∀ N ∈ AuxNs195 κ (θ y) y w 0, ∃ y', T N x y' ∧
      aux_sym_6353 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.aux_decl_194 hy aux_sym_1065 (st _ (neg_mem m)) k)
    have := M.aux_sym_8472 Z _ _ _ a
    rw [← M.aux_lem_10059 Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, aux_sym_9551, -, a1, a2, a3, -, -, aux_sym_6438⟩ := aux_sym_1065.split P le_rfl k
    refine ⟨_, a3 ▸ M.aux_sym_1110 y hy r e t aux_sym_9551 fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.aux_eq_lem_4092] at aux_sym_6438
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at aux_sym_6438 ⊢
    generalize y - θ y E = u
    have := P.aux_sym_4426 (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end AuxNs188

end aux_sym_6671.N.A
