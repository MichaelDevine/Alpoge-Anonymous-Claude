import Proofs.MvPolynomial.MvpolyMatrixDetEq74
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq16
import Proofs.Matrix.MatrixSubmoduleLinearMap10
import Proofs.MvPolynomial.MvpolyMatrixDet207

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.G.AuxNs3346
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4804 MvPolynomial
variable {D : AuxStruct54} {U : aux_sym_5898 D.n}

variable (D U) in
def nz : aux_sym_5898 D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem aux_iff_lem_1204 {x : aux_sym_3583 D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [aux_eq_lem_10312, neg_mem_iff]
theorem aux_iff_lem_375 {y : aux_sym_3583 D.n ℝ} : y ∈ aux_sym_4713 (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 u ∈ aux_sym_4713 U := by
  simp only [L.aux_lem_33201, aux_iff_lem_1204, aux_eq_lem_3564]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def aux_sym_8744 : aux_sym_5898 (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (linearMapDef_122 ℚ)
theorem aux_lem_12392 {a b : aux_sym_3583 D.n ℚ} : aux_sym_5035 a b ∈ aux_sym_8744 D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (aux_iff_lem_1301 p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem aux_iff_lem_2016 {a b : aux_sym_3583 D.n ℝ} : aux_sym_5035 a b ∈ aux_sym_4713 (aux_sym_8744 D U) ↔ a ∈ aux_sym_4713 (nz D U) ∧ b - a ∈ aux_sym_4713 U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ aux_sym_5035 a b = aux_sym_5035 (φ ∘ a) (φ ∘ b) := fun φ => aux_eq_lem_10637 a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.aux_lem_33201, e, e', aux_lem_12392, forall_and]
theorem aux_lem_15443 (h : D.Sub U) : (aux_sym_2382 D D).Sub (aux_sym_8744 D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := aux_sym_1815 (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := aux_sym_1815 (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := aux_lem_12392.1 hx
  obtain ⟨c', d'⟩ := aux_lem_12392.1 hz
  have e : ad (aux_sym_1102 D.L D.L) ℚ (aux_sym_5035 a b) *ᵥ aux_sym_5035 a' b' = aux_sym_5035 (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [aux_eq_lem_1883, aux_eq_lem_2886]
  refine e.symm ▸ aux_lem_12392.2 ⟨aux_iff_lem_1204.2 fun u hu => ?_, ?_⟩
  · rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (aux_iff_lem_1204.1 c _ (aux_iff_lem_1204.1 c' u hu)) (aux_iff_lem_1204.1 c' _ (aux_iff_lem_1204.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [aux_eq_lem_10312 a', aux_sym_6328]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (aux_iff_lem_1204.1 c _ d')) (aux_iff_lem_1204.1 c' _ d)
theorem aux_iff_lem_1841 {y a b : aux_sym_3583 D.n ℝ} (h : D.aux_sym_5787 U y) : aux_sym_5035 a b ∈ (aux_sym_2382 D D).aux_sym_179 (aux_sym_8744 D U) (aux_sym_5035 y y) ↔ D.aux_sym_5787 U a ∧ b ∈ D.aux_sym_179 U a := by
  have m := aux_iff_lem_375.2 h.2.2
  have e : (aux_sym_5035 a b - aux_sym_5035 y y ∈ aux_sym_4713 (aux_sym_8744 D U)) ↔ a ∈ aux_sym_4713 (nz D U) ∧ b - a ∈ aux_sym_4713 U := by
    rw [aux_eq_lem_2964, aux_iff_lem_2016, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((aux_iff_lem_1557 a b).1 k.1).1, h.2.1, aux_iff_lem_375.1 (e.1 k.2).1⟩, ((aux_iff_lem_1557 a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(aux_iff_lem_1557 a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨aux_iff_lem_375.2 k.1.2.2, k.2.2⟩⟩⟩
theorem aux_iff_lem_1736 (lv : F.aux_sym_3085) {M : ℕ} (h3 : 3 ∣ M) {y p q : aux_sym_3583 D.n ℝ} (h : D.aux_sym_5787 U y) :
    aux_sym_5035 p q ∈ aux_sym_1032 ((aux_sym_2382 D D).aux_sym_5807 M) ((aux_sym_2382 D D).aux_sym_179 (aux_sym_8744 D U) (aux_sym_5035 y y)) ↔
      ∃ a, D.aux_sym_5787 U a ∧ p ∈ aux_sym_1032 (D.aux_sym_5807 M) {a} ∧ q ∈ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (aux_iff_lem_81 lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := aux_sym_1815 (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (aux_iff_lem_1301 _ _ _ _).1 (e.trans (aux_eq_lem_1239 α β a b))
    exact ⟨a, ((aux_iff_lem_1841 h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((aux_iff_lem_1841 h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨aux_sym_352 α β, (aux_iff_lem_81 lv h3 _).2 ⟨α, c, β, d, rfl⟩, aux_sym_5035 _ b, (aux_iff_lem_1841 h).2 ⟨k, hb⟩, (aux_eq_lem_1239 α β _ b).symm⟩

theorem rel (ch : N.aux_sym_8136) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (base : auxDef_369) (alg : auxDef_9491) : auxDef_3761 := by
  intro D M κ _ θ 𝒯 m0 aux_sym_9946 B U
  by_cases ex : ∃ y, D.aux_sym_5787 U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (aux_sym_2382 D D) M m0 aux_sym_9946
  have aux_sym_10648 : (aux_sym_2382 D D).aux_sym_5787 (aux_sym_8744 D U) (aux_sym_5035 y y) := L.aux_lem_4423 ⟨(aux_iff_lem_1557 y y).2 ⟨h.1, h.1⟩, aux_lem_15443 h.2.1,
    aux_iff_lem_2016.2 ⟨aux_iff_lem_375.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 aux_sym_9946 E _ _ aux_sym_10648).1.1
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := B.full
  obtain ⟨l, -, aux_sym_9634⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (aux_sym_5035 p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have aux_sym_4243 : (aux_sym_2382 D D).AuxStruct153 M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (aux_sym_9634 _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := aux_sym_6831 D.X D.X θ θ (fun p q => eval (Θ (aux_sym_5035 p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (aux_sym_4002 _ _).1 (aux_lem_24414 ch cn lv aux_sym_9946 aux_sym_4243 hq)) fun p hp => (aux_sym_4002 _ _).1 (aux_lem_877 ch cn lv aux_sym_9946 aux_sym_4243 hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 aux_sym_3389 => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (aux_sym_5035 p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (aux_sym_5035 p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aux_lem_5346 (ho i).1, aux_lem_5346 (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 aux_sym_3389)), pow_eq_zero_iff aux_sym_5270.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.aux_sym_5355 U y, fun x k => (aux_le_lem_1167 h k.1).antisymm (aux_le_lem_1167 k h.1), fun p hp q hq a b a0 aux_sym_3389 => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (aux_iff_lem_1736 lv aux_sym_9946 h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(aux_iff_lem_1557 p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 aux_sym_3389).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 aux_sym_3389).2 (k.2 F hF)⟩

end aux_sym_6671.G.AuxNs3346
