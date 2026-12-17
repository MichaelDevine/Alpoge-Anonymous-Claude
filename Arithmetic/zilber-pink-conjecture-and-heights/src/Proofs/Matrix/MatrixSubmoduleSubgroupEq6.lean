import Proofs.Matrix.MatrixSubmoduleLinearMap68

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_8984
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_7646
open aux_sym_9078 (aux_sym_3628 AuxNs196 Lie aux_sym_5458 aux_sym_822 aux_sym_5808 AuxNs1940 aux_sym_5591 aux_sym_345 aux_sym_9136)
open aux_sym_2832 (aux_sym_10858 co aux_sym_5353 AuxNs3229 aux_sym_2836 DetComplexDerivStruct)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {Γ : Subgroup (aux_sym_5527 n)}

theorem aux_lem_25535 (f : aux_sym_9078.AuxNs6594) {γ : aux_sym_5458 g} {σ : aux_sym_3628 g} (h : AuxNs1940 4 γ.1 1) (m : σ ∈ aux_sym_5808 g) (k : aux_sym_9078.aux_sym_47 γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : aux_sym_9078.aux_sym_4713 (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : aux_sym_9078.aux_sym_179 ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.fld_267 g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.fld_2217 g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, aux_sym_9078.aux_sym_2941], fun A p => by simp [z A p, aux_sym_9078.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : aux_sym_345 γ.1 * J _ ℚ * (aux_sym_345 γ.1)ᵀ = J _ ℚ := ((f.fld_1768 g).2.1 γ).1
  rw [c (J _ ℚ), show (aux_sym_345 γ.1)ᵀ = aux_sym_345 γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : aux_sym_345 (γ * γ).1 = aux_sym_345 (1 : aux_sym_5458 g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [aux_sym_1641, aux_eq_lem_4341]; simpa using this
  have aux_sym_7098 : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.fld_1457 _ γ.1 v 2 h two_pos (by rw [aux_sym_7098, one_mulVec])).trans (one_mulVec v).symm))
theorem aux_sym_6847 (a : AuxStruct182) : aux_sym_2832.aux_sym_220.AuxNs165 := ⟨a.G.f.fld_1768, a.G.f.fld_1605, a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447⟩
theorem aux_lem_26172 (a : AuxStruct182) {β : aux_sym_5458 (g + r)} {T} (p : AuxNs3229 β) (h : AuxNs1940 4 (aux_sym_2832.aux_sym_8626 β.1) 1) (m : T ∈ aux_sym_10858 g r) (k : aux_sym_9078.aux_sym_47 β.1 T = T) :
    β = 1 := by
  have H := aux_sym_6847 a
  obtain ⟨γ, b, c, d⟩ := H.aux_decl_456 p
  obtain rfl : γ = 1 := aux_lem_25535 (σ := aux_sym_2832.aux_sym_358 T) a.G.f (H.aux_eq_lem_10275 d ▸ h) m.2 ((H.aux_eq_lem_10667 d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (aux_sym_2832.aux_sym_220.aux_lem_20493 (H.aux_lem_8711 (aux_sym_345 (1 : aux_sym_5458 g).1) (aux_sym_2832.aux_sym_220.aux_sym_6010 b) d.aux_sym_4960 v))
  rw [H.aux_lem_22877 hσ v hs d, aux_sym_2832.aux_sym_324] at k
  have aux_sym_5336 := congrArg aux_sym_2832.aux_sym_4028 k
  have aux_sym_5555 := congrArg aux_sym_2832.aux_sym_9323 k
  rw [H.aux_eq_lem_12786 hσ _ hs', H.aux_eq_lem_12786 hσ _ hs, aux_eq_lem_4341, show aux_sym_9078.toR 1 = 1 from aux_eq_lem_9661, Matrix.one_mul, add_eq_left] at aux_sym_5336
  rw [H.aux_eq_lem_5798 hσ _ hs', H.aux_eq_lem_5798 hσ _ hs, add_eq_left, aux_sym_2832.aux_sym_220.aux_sym_76, aux_sym_5336, (aux_lem_25542 _).1, smul_zero, add_zero] at aux_sym_5555
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show aux_sym_2832.aux_sym_220.aux_sym_6010 b = 0 from Matrix.ext fun i j => by simpa [aux_sym_2832.aux_sym_4062] using congrFun (congrFun aux_sym_5336 i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [aux_sym_2832.aux_sym_4062, aux_sym_2832.aux_sym_267] using congrFun (congrFun aux_sym_5555 i) j, aux_eq_lem_4341]
  exact ((a.l.fld_164 g r).1 ℚ).2.1.trans aux_eq_lem_4341.symm
theorem aux_le_lem_7810 (aux_sym_3452 : aux_sym_2832.aux_sym_604.aux_sym_4553) {N : ℕ} (h : 0 < M) (d : N ∣ M) : aux_sym_5353 g r M ≤ aux_sym_5353 g r N :=
  let ⟨_, k⟩ := (aux_sym_3452 g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem iff_of_complex_lem_16 {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    aux_sym_5591 (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ aux_sym_5591 x x' ∧ aux_sym_5591 y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem aux_decl_11 (a : AuxStruct182) {𝒯 h_step_53088} (b : DetComplexDerivStruct g r M 𝒯) (l : aux_sym_9078.AuxNs5727 g' M h_step_53088) {s s'} {σ σ' : aux_sym_3628 g'} (p : s ∈ aux_sym_10858 g r) (p' : s' ∈ aux_sym_10858 g r)
    (q : σ ∈ aux_sym_5808 g') (q' : σ' ∈ aux_sym_5808 g') : aux_sym_5591 (co M (aux_sym_2836 (g := g') (r := 0) s σ)) (co M (aux_sym_2836 (g := g') (r := 0) s' σ')) ↔
      aux_sym_5591 (co M s) (co M s') ∧ aux_sym_5591 (aux_sym_9136 M σ) (aux_sym_9136 M σ') := by
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := aux_sym_6691 g r M
  have k : ∀ s ∈ aux_sym_10858 g r, ∀ σ ∈ aux_sym_5808 g', co M (aux_sym_2836 (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * aux_sym_9136 M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (aux_lem_19280.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((aux_sym_8407 σ (aux_lem_19280.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.fld_1605 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact iff_of_complex_lem_16 (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem aux_iff_lem_1434 : Eqv D.aux_decl_417 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from eq_zero_of_linear_map_lem_18 (aux_sym_6164.linear_map_complex_iff_of_submodule_lem.1 o), aux_eq_zero_lem_1359, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [aux_eq_zero_lem_1359, add_zero, mul_one]⟩⟩

variable (e : AuxNs79 D μ₀ r B 𝔲)
def aux_sym_1905 (M : ℕ) (Λ : Subgroup (aux_sym_5527 B.D.n)) : Subgroup (aux_sym_5527 n) where
  carrier := {γ | ∃ β ∈ aux_sym_5353 g r M, ∃ δ ∈ Λ, AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [aux_sym_1641, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [aux_eq_lem_4341, show aux_sym_5088 _ = _ from aux_eq_lem_9070, show aux_sym_5088 _ = _ from aux_eq_lem_9070]; exact aux_sym_9384 e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.aux_decl_130 (aux_eq_lem_13438 β).2 (aux_lem_692 δ).2 (aux_lem_692 _).1⟩
variable (a : AuxStruct182)
include a
theorem aux_sym_204 (lv : F.aux_sym_3085) {𝒯 Λ s t} (b : DetComplexDerivStruct g r M 𝒯) (p : e.subgroupDef_3 M Γ) (i : AuxNs73 D μ₀ Γ s) (j : aux_sym_4729.AuxNs73 B.D.L B.D.y₀ Λ t) :
    AuxNs73 D μ₀ (aux_sym_1905 e M Λ) (s * t) := by
  classical
  have : ∀ t : aux_sym_5527 B.D.n, ∃ u : aux_sym_5527 n, ∀ γ, ∀ β ∈ aux_sym_5353 g r M, ∀ δ, t⁻¹ * δ ∈ Λ → AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ) → u⁻¹ * γ ∈ aux_sym_1905 e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [aux_sym_1641, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _, show aux_sym_5088 _ = _ from aux_eq_lem_4990 _ _]
      exact (R.aux_decl_130 (aux_eq_lem_13438 _).2 (aux_lem_692 _).2 (aux_lem_692 _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.aux_decl_416 a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ aux_sym_9368
  obtain ⟨y, aux_sym_2778, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 aux_sym_2778, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem aux_lem_4589 {𝒯 β} (b : DetComplexDerivStruct g r M 𝒯) (d : 2 ∣ M) (s : β ∈ aux_sym_5353 g r M) : AuxNs1940 4 (aux_sym_2832.aux_sym_8626 β.1) 1 := fun i j =>
  (b.aux_sym_6874 β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := aux_decl_695 e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem aux_decl_78 {c : aux_sym_2281.aux_sym_280 B.D.L B.D.y₀ g' m} {τ 𝒯} (aux_sym_4565 : aux_sym_4729.B.aux_sym_10258 c τ) (pt : aux_sym_2281.auxDef_2992) (b : DetComplexDerivStruct (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ aux_sym_8060 D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ aux_sym_94 D μ₀, γ.1.map Int.cast *ᵥ μ ∈ aux_sym_94 D μ₀) (sep : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀,
      aux_sym_5591 (co M (aux_sym_178 e τ μ)) (co M (aux_sym_178 e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    aux_sym_3340 D μ₀ Γ (aux_sym_10858 (g + g') (r + 0)) (co M) (aux_sym_2832.aux_sym_604.AuxNs576 M) (aux_sym_178 e τ) := by
  have aux_sym_5495 : Set.MapsTo (aux_sym_178 e τ) (aux_sym_94 D μ₀) (aux_sym_10858 _ _) := fun μ h => (complex_eq_lem_347 e a aux_sym_4565 h).1
  have s1 : ∀ W ⊆ aux_sym_94 D μ₀, aux_decl_279 (aux_sym_10858 _ _) (co M) (aux_sym_178 e τ) W = aux_sym_9078.aux_sym_1032 (aux_sym_5353 _ _ M) (aux_sym_178 e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (aux_sym_5495 (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨aux_sym_9003, aux_sym_6212⟩ := (b.mem β).1 o
      exact ⟨(aux_sym_6847 a).aux_sym_7798 aux_sym_9003 (aux_sym_5495 (w q)), μ, q, aux_sym_6212 _ (aux_sym_5495 (w q))⟩⟩
  have s2 : ∀ W ⊆ aux_sym_94 D μ₀, aux_decl_279 (aux_sym_10858 _ _) (co M) (aux_sym_178 e τ) (aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) W) = aux_sym_9078.aux_sym_1032 (aux_sym_5353 _ _ M) (aux_sym_178 e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := aux_iff_lem_1434.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, aux_iff_lem_1434.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨aux_sym_5495, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := aux_sym_4418 e (U := U) u a aux_sym_4565 pt q
    exact ⟨_, _, k, aux_le_lem_3587 _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a aux_sym_4565 pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨h_step_24355, T', x, -, y, w⟩ := aux_sym_2832.aux_sym_220.U.aux_sym_10496.aux_sym_10976 ⟨aux_sym_6847 a, a.G.f.fld_267, a.G.f.fld_1852, a.G.f.fld_2942, a.G.f.fld_2676, a.l.fld_1691, a.l.fld_664, a.l.fld_2166,
      a.l.fld_1393, a.l.fld_2917, a.b.hB1⟩ b p u t1 (aux_le_lem_3587 _) z
    obtain ⟨U, u, ne, k⟩ := aux_decl_16 e a aux_sym_4565 pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end AuxNs5875.aux_sym_8984
