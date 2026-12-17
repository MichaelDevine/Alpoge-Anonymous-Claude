import Proofs.General.AuxLemmas1553
import Proofs.Matrix.MatrixSubmoduleLinearMap69

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def AuxNs149 (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, AuxNs3073 z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem aux_sym_9483 {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace AuxNs188
variable (M : AuxNs188 κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, AuxNs3073 u S) (aux_sym_9307 : AuxNs3073 z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * aux_sym_6353 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ aux_sym_6353 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → aux_sym_6353 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → aux_sym_6353 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub aux_sym_9307 red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : aux_sym_9152 ρ φ₁) (aux_sym_8663 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      AuxNs2322 (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, AuxNs149 (aux_sym_1473 bs a 0) w ∧ ∀ k, aux_sym_3464 ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ AuxNs149 (aux_sym_1473 bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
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
  have ok : ∀ k, AuxNs149 (aux_sym_1473 bs a 0) (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.aux_sym_1028 _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, aux_sym_9483 fun _ => E.aux_sym_9019 _⟩
  obtain ⟨B, hB⟩ := M.aux_decl_173 m0 (aux_sym_9805 r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (aux_sym_2504.aux_sym_179 e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, aux_sym_9805 r, fun P => E.aux_sym_9019 _, aux_sym_1403, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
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
end aux_sym_6671.N.A
namespace aux_sym_6671.N.aux_sym_10325
open Matrix Complex Filter Topology aux_sym_6671.L
open NormedSpace (exp)
def AuxStruct77 (D : AuxStruct54) (B : ℝ) (Y : aux_sym_3583 D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.aux_sym_1065 (I • aux_sym_135 Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.aux_sym_6532 x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : AuxStruct54} {m : ℕ} {N : Fin m → aux_sym_3583 D.n ℤ}
theorem aux_sym_5694 (s2 : aux_sym_9078.aux_sym_7370) (P : aux_sym_5527 D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (aux_sym_3583 D.n ℝ))
    (χ : aux_sym_3583 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (aux_sym_7793 D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.aux_sym_22 P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, aux_sym_8407, aux_sym_6691⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (aux_sym_3583 D.n ℝ), (∀ x i, bs.repr x i = (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = aux_sym_7426 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (aux_eq_lem_10532 P).1 (aux_eq_lem_10532 P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.aux_sym_22 P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, aux_sym_8407, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : aux_sym_7426 ℝ P⁻¹ = aux_sym_4062 (aux_sym_7426 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [aux_sym_8407, e] at h ⊢
    refine (congrFun ((eq_of_matrix_lem_481 _ _).trans (congrArg aux_sym_8218 (eq_of_matrix_linear_map_lem_13 φ _ x).symm)) i).trans ?_
    rw [aux_sym_8218, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y) (aux_sym_7426 ℝ P *ᵥ a) v = a ⬝ᵥ ((aux_sym_7426 ℝ P)ᵀ * D.aux_sym_6532 y * aux_sym_7426 ℝ P) *ᵥ aux_sym_7426 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [aux_sym_1750, mulVec_mulVec, mul_assoc, (aux_eq_lem_10532 P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have aux_sym_5336 := fun v => k (aux_sym_7426 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (aux_sym_7426 ℝ P), (aux_eq_lem_10532 P).1, one_mulVec] at aux_sym_5336
  simp only [aux_sym_8407, aux_sym_6691]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (aux_sym_5336 x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((aux_sym_5336 v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (aux_sym_7426 ℝ P⁻¹), (aux_eq_lem_10532 P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem aux_lem_18148 : aux_sym_3334 D := aux_sym_3558 aux_lem_7866 aux_lem_18016 aux_lem_24183 MatrixComplexNs6.aux_lem_21744
  (MatrixSubmoduleNs11.aux_sym_9393 aux_lem_6194 aux_lem_11768 (MatrixDetNs35.aux_sym_1032 aux_lem_6194 aux_lem_11768) MatrixComplexNs6.aux_lem_21744)
section
variable {x₀ E w : aux_sym_3583 D.n ℝ} (M : aux_sym_3334 D) (m0 : x₀ ∈ D.X) (T : A.AuxNs2322 (aux_decl_176 D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.ev w 2)
include hN
theorem aux_eq_zero_lem_1131 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.aux_sym_1303 (hN i) (hN j)
  have b := (aux_sym_9222 M m0 T (hN i) (hN j) (hN k)).1
  rw [aux_lem_24962, aux_lem_24962, aux_lem_24962, ← map_mul, ← map_mul] at b
  rw [aux_lem_24962, show aux_sym_8218 (aux_sym_7755 (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (aux_sym_1573 : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → AuxStruct77 D B (∑ j, t j • aux_sym_8218 (aux_sym_7755 (N j))))
include aux_sym_1573
theorem pos' (ev : submoduleContinuousExpDef) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.aux_sym_1065 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), aux_sym_1573 _ h⟩
  rw [aux_sym_5690]
  generalize ∑ j, (z j).re • aux_sym_8218 (aux_sym_7755 (N j)) = S at a
  generalize ∑ j, (z j).im • aux_sym_8218 (aux_sym_7755 (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (aux_sym_135 S) *ᵥ aux_sym_135 Y = 0 := (aux_eq_lem_7300 S Y).trans ((congrArg aux_sym_135 (T.aux_sym_1303 a b.1)).trans (map_zero (linearMapComplexDef_12 _)))
  have e : D.e2 (aux_sym_135 S + I • aux_sym_135 Y) = D.e2 (aux_sym_135 S) * D.e2 (I • aux_sym_135 Y) := (congrArg aux_sym_7377 (aux_sym_5935 _ _)).trans (aux_eq_lem_7702
    (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, mulVec_smul, c, smul_zero, aux_eq_zero_lem_1359]))
    (by simp only [aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, (aux_sym_9222 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [aux_sym_8511, Matrix.mul_smul, (aux_sym_9222 M m0 T a a b.1).2, smul_zero]))
  have := aux_lem_20500 (g := D.e2 (I • aux_sym_135 Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (aux_sym_9222 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem aux_sym_6964 (aux_sym_1524 : auxDef_11238) (aux_sym_4182 : auxDef_8225) {K : Set (aux_sym_3583 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.aux_sym_1065 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := aux_sym_4182 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • aux_sym_8218 (aux_sym_7755 (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := aux_sym_1573 t h x (cp.2 hx)
  rw [aux_sym_2279] at k
  obtain rfl := (((aux_sym_1524 D).2.2 x (cp.2 hx)).2.2.2 _ y ((aux_sym_1524 D).1 _ (by
    rw [aux_sym_8511, smul_pow, pow_three' (ad D.L ℂ _), (aux_sym_9222 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • aux_sym_8218 (aux_sym_7755 (N j)) from
    funext fun i => by simp [aux_sym_8218, aux_sym_7755, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def aux_sym_4952 (D : AuxStruct54) (w : aux_sym_3583 D.n ℝ) : Prop := ∃ x₀ ∈ D.X, aux_sym_10665.G.AuxNs2322 D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.AuxNs2322 (aux_decl_176 D x₀) x₀ E w
theorem submodule_eventually_iff_lem (P : aux_sym_5527 D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (aux_sym_3583 D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.aux_sym_22 P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (aux_sym_3583 D.n ℝ)) (m : ℕ) (w : Option (Fin m) → aux_sym_3583 D.n ℝ) (S : Fin m → aux_sym_3583 D.n ℝ)
      (C : Set (aux_sym_3583 D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (aux_sym_7426 ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ aux_sym_4952 D (w none) ∧
      (∀ o, A.AuxNs149 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, aux_sym_4713 V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → aux_sym_3583 D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → AuxStruct77 D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.aux_sym_1065 (I • aux_sym_135 (∑ j, t j • S j)) x y := by
  have M : aux_sym_3334 D := aux_lem_18148
  obtain ⟨φ, R⟩ := aux_sym_638 (D := D)
  obtain ⟨bs, χ, C, aux_sym_8407, aux_sym_8663, h0, aux_sym_3555⟩ := aux_sym_5694 aux_sym_9078.aux_lem_29813 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, aux_sym_3991, aux_sym_1403, v0, vr, ⟨a, ok, aux_sym_1009⟩, hs, aux_sym_1573, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, aux_sym_3555 y k⟩) R aux_sym_8663
  obtain ⟨p1, p2, -, aux_sym_2364⟩ := T.aux_sym_187 (M.aux_sym_7325 x₀ m0) rfl aux_sym_3991
  choose aux_sym_1009 u u1 aux_sym_8753 using aux_sym_1009
  have e := fun k => eq_of_submodule_lem_9 (aux_sym_1009 k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := SubmoduleLinearMapNs3.aux_decl_194 _ r (fun k => aux_sym_6682 (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => aux_sym_1403 u v)
    (le_bot_iff.1 (aux_sym_2070.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.aux_sym_1473 bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => aux_sym_8218 (aux_sym_7755 (N j)), A.AuxNs195 (aux_sym_4428 D) (aux_decl_176 D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.aux_iff_lem_1007.trans (forall_congr' fun i => by rw [aux_sym_8407, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨aux_sym_10142 m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨aux_sym_8753 _, (u1 _).ge.trans ((aux_sym_1403 (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (aux_sym_1573 x hx _ (A.sum_mem_lem_37 hY ht)).imp fun y q =>
      ⟨q.1, ((aux_sym_1750 _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, aux_sym_8753, _, Y, u4, h_step_45198, h_step_16111⟩ => ⟨x, aux_sym_8753, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, h_step_45198,
        a3 Y ((e _).ge u4.1) ▸ h_step_16111⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact aux_sym_2364 v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end aux_sym_6671.N.aux_sym_10325
namespace aux_sym_6671.aux_sym_10665.G
open Matrix Filter Topology aux_sym_6671.L NormedSpace
theorem sum_iff_lem_7 {D : AuxStruct54} {x h : aux_sym_3583 D.n ℝ} (t : AuxNs2322 D.L x h) {X : aux_sym_3583 D.n ℚ} (hX : aux_sym_8218 X ∈ aux_sym_5578 D.L h)
    (e : ∀ u ∈ aux_sym_7418 D.L h 1, ad D.L ℝ (aux_sym_8218 X) *ᵥ u = u) : ∃ π : Fin 5 → aux_sym_5046 D.n ℚ,
    (∀ E : Fin 5 → aux_sym_5046 D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (aux_sym_8218 X) * E i = (aux_sym_115 i : ℝ) • E i) ↔ E = fun i => aux_sym_4062 (π i)) ∧
    (∀ u, aux_sym_8218 u ∈ aux_sym_7418 D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.AuxNs199 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, aux_sym_4936⟩ := t.aux_sym_4629 hX e
  have h_step_1272 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := aux_nonempty_lem_25 (hg.aux_sym_8060 eg hx).2 (aux_eq_lem_5542 (h := aux_sym_8218 X) (hg.aux_sym_8060 eg hx) (by
    rw [aux_sym_4936, hg.aux_sym_2332 eg, mulVec_mulVec, mul_assoc, h_step_1272, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = aux_sym_115 i := fun s m => by
    obtain ⟨v, v0, aux_sym_6589⟩ := c.aux_sym_7358 s m
    have h2 := (hg.aux_decl_130 eg).aux_sym_1028 (aux_sym_8218 X) v
    rw [aux_sym_6589, mulVec_smul, aux_sym_4936, mulVec_mulVec h, h_step_1272, one_mulVec] at h2
    exact t.aux_sym_118 (aux_iff_lem_1556.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (aux_sym_115 i) • c.E (aux_sym_115 i) := fun f =>
    (c.ext f (∑ i, f (aux_sym_115 i) • fun x : ℝ => if x = aux_sym_115 i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [aux_lem_25076.eq_iff]).trans (by simp only [map_sum, map_smul, aux_sym_6941.E])
  let ι : aux_sym_5046 D.n ℚ →+* aux_sym_5046 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have aux_sym_10448 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (aux_sym_115 i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((aux_sym_115 i - aux_sym_115 j)⁻¹ : ℚ) : ℝ) • (id - (aux_sym_115 j : ℝ) • 1)) fun j _ =>
        ⟨(aux_sym_115 i - aux_sym_115 j)⁻¹ • (ad D.L ℚ X - aux_sym_115 j • 1), by
          show _ = c.F _
          rw [aux_sym_10448, map_sub, aux_sym_10448, map_one, map_smul, map_sub, map_smul, map_one, c.id, aux_eq_lem_11692]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (aux_sym_115 i : ℝ) - aux_sym_115 j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (aux_lem_25076.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (aux_lem_25076.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (aux_sym_8218 X) *ᵥ E j *ᵥ v = (aux_sym_115 j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (aux_sym_115 i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show aux_sym_4062 (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.aux_sym_1688 (k j) (Rat.cast_injective.ne (aux_lem_25076.ne n))) (by simp), c.aux_eq_lem_14386 (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show aux_sym_4062 (π i) = _ from hπ i, c.aux_eq_lem_5794]
  · have := c.aux_eq_lem_14386 (a := aux_sym_115 4) ((e _ ha).trans (by rw [show aux_sym_115 4 = 1 by norm_num [aux_sym_115], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from eq_of_matrix_lem_481 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, aux_sym_6941.E, aux_sym_6941.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, aux_lem_25076.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_mem_lem_10 D ((-2 * Real.log s) • aux_sym_8218 X)
  rw [aux_sym_8511, show (-2 * Real.log s) • ad D.L ℝ (aux_sym_8218 X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aux_sym_10448, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [aux_sym_115, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (aux_sym_8218 z)
    rw [show ι α *ᵥ _ = _ from eq_of_matrix_lem_481 _ _, aux_eq_lem_11692, aux_eq_lem_11692] at this
    rw [map_mul, map_mul]
    exact this

end aux_sym_6671.aux_sym_10665.G
