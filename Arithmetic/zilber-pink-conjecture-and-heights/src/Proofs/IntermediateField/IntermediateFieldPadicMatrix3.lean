import Proofs.Padic.PadicMatrixTrace
import Proofs.Matrix.MatrixSubmoduleLinearMapEq53

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs2526
open Matrix aux_sym_3199 Filter Topology IntermediateField
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_345)

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pp (k : ℕ) : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
def aux_sym_8736 (u : ℕ → Matrix ι ι ℤ) (V : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ d, 0 < d → Tendsto (fun k => aux_sym_3384 l (u (d * l ^ k))) atTop (𝓝 V)
theorem aux_sym_8736.aux_sym_62 {u : ℕ → Matrix ι ι ℤ} {V : Matrix ι ι ℚ_[l]} (h : aux_sym_8736 u V) :
    Tendsto (fun k => aux_sym_3384 l (u (l ^ k))) atTop (𝓝 V) := by simpa only [one_mul] using h 1 one_pos
variable (l) in
theorem matrix_mem_lem_9 {u u' : ℕ → Matrix ι ι ℤ} (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u N - u N') i j)
    (h' : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (u' N - u' N') i j)
    (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (u' N * u N - 1) i j) :
    ∃ V : (Matrix ι ι ℚ_[l])ˣ, (V.1 ∈ padicMatrixSubringDef l ∧ V⁻¹.1 ∈ padicMatrixSubringDef l) ∧ aux_sym_8736 u V.1 ∧ aux_sym_8736 u' V⁻¹.1 := by
  obtain ⟨V, m, a⟩ := aux_lem_18964 l h
  obtain ⟨V', m', a'⟩ := aux_lem_18964 l h'
  have e1 : V' * V = 1 := aux_eq_lem_283 (A := fun k => u' (l ^ k) * u (l ^ k)) (B := fun _ => 1)
    (by simp only [map_mul]; exact (aux_sym_8736.aux_sym_62 a').mul (aux_sym_8736.aux_sym_62 a)) (by simp only [map_one]; exact tendsto_const_nhds)
    fun k => e _ (pp k)
  exact ⟨⟨V, V', mul_eq_one_comm.1 e1, e1⟩, ⟨m, m'⟩, a, a'⟩
theorem aux_lem_7017 {A B : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (a : Tendsto (fun k => aux_sym_3384 l (A k)) atTop (𝓝 X))
    (h : ∀ k i j, ((l ^ k : ℕ) : ℤ) ∣ (A k - B k) i j) : Tendsto (fun k => aux_sym_3384 l (B k)) atTop (𝓝 X) := by
  have : Tendsto (fun k => aux_sym_3384 l (A k - B k)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => aux_sym_8312 fun k => h k i j
  simpa only [map_sub, sub_sub_cancel, sub_zero] using a.sub this
theorem tendsto_nhds_of_matrix_lem_5 {A : ℕ → Matrix ι ι ℤ} {X : Matrix ι ι ℚ_[l]} (h : Tendsto (fun k => aux_sym_3384 l (A k)) atTop (𝓝 X)) {a : ι → ℤ}
    {b : ℕ → ι → ℤ} {d : ℕ} (c : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (A k *ᵥ a - b k) i) :
    Tendsto (fun k i => (b k i : ℚ_[l])) atTop (𝓝 (X *ᵥ fun i => (a i : ℚ_[l]))) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (tendsto_finset_sum Finset.univ fun j _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j).mul_const (a j : ℚ_[l])).sub
    (aux_sym_8312 fun k => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c k i))
  simpa [mulVec, dotProduct] using this
theorem aux_sym_138 (V : (Matrix ι ι ℚ_[l])ˣ) : ∃ γ : (Matrix ι ι ℚ)ˣ, ∀ a b, V.1 * aux_sym_4055 _ a = aux_sym_4055 _ b * V.1 → γ.1 * a * γ⁻¹.1 = b := by
  obtain ⟨φ, h⟩ := aux_sym_9567 (Padic.denseRange_ratCast l) V.1 (O := {x | x.det ≠ 0})
    ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds ((isUnit_iff_isUnit_det _).1 V.isUnit).ne_zero)
  obtain ⟨γ, e⟩ : IsUnit (V.1.map φ) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => h (by
    rw [← RingHom.map_det, z, map_zero]))
  exact ⟨γ, fun a b k => by rw [Units.mul_inv_eq_iff_eq_mul, e, ← aux_sym_6485, k, aux_eq_lem_4021]⟩

variable {D : AuxStruct54} {g : ℕ} {U U' : aux_sym_5898 D.n} {u : ℕ → aux_sym_5046 D.n ℤ} {v : ℕ → AuxNs196 g ℤ} {w : aux_sym_5046 D.n ℚ_[l]} {V : AuxNs196 g ℚ_[l]}
theorem aux_sym_3262 (h : aux_sym_8736 v V) {a b : AuxNs196 g ℚ} (k : aux_sym_9078.aux_sym_5838 v v a b) : V * aux_sym_4055 _ a = aux_sym_4055 _ b * V := by
  obtain ⟨d, A, B, p, e1, e2, c⟩ := k
  have : V * aux_sym_3384 l A = aux_sym_3384 l B * V := aux_eq_lem_283 (A := fun k => v (l ^ k) * A) (B := fun k => B * v (l ^ k))
    (by simp only [map_mul]; exact h.aux_sym_62.mul_const _) (by simp only [map_mul]; exact h.aux_sym_62.const_mul _) fun k => c _ (pp k)
  rw [← eq_of_matrix_lem_277, ← eq_of_matrix_lem_277, show aux_sym_7081 A = _ from e1, show aux_sym_7081 B = _ from e2, aux_eq_lem_9471, aux_eq_lem_9471, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (by exact_mod_cast p.ne') this
theorem aux_sym_5619 {σ : ℂ ≃+* ℂ} {τ τ' : aux_sym_3628 g} (m : aux_sym_9078.AuxNs1714 σ τ τ' v) (h : aux_sym_8736 v V) (X : AuxNs196 g ℚ_[l]) :
    aux_sym_92 V * V * X = X * (aux_sym_92 V * V) := by
  choose κ _ c using fun k => m.mul (l ^ k) (pp k)
  have aux_sym_8928 : aux_sym_3384 l (J (Fin g) ℤ) = J (Fin g) ℚ_[l] := Matrix.map_J _ _
  have t : Tendsto (fun k => aux_sym_3384 l ((v (l ^ k))ᵀ * J (Fin g) ℤ * v (l ^ k))) atTop (𝓝 (Vᵀ * J (Fin g) ℚ_[l] * V)) := by
    simp only [map_mul, aux_sym_8928]
    exact (((continuous_id.matrix_transpose.tendsto V).comp h.aux_sym_62).mul_const _).mul h.aux_sym_62
  have t2 := (aux_lem_7017 t c).const_mul (-J (Fin g) ℚ_[l])
  have e : ∀ k, -J (Fin g) ℚ_[l] * aux_sym_3384 l (κ k • J (Fin g) ℤ) = κ k • 1 := fun k => by
    rw [map_zsmul, aux_sym_8928, mul_smul_comm, neg_mul, J_squared, neg_neg]
  simp only [e] at t2
  rw [show aux_sym_92 V * V = -J (Fin g) ℚ_[l] * (Vᵀ * J (Fin g) ℚ_[l] * V) by simp only [aux_sym_92, mul_assoc]]
  exact tendsto_nhds_unique (t2.mul_const X) ((t2.const_mul X).congr fun k => by
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
theorem aux_sym_1814 (h : aux_sym_8736 u w) (c : AuxNs339 u U U') : ∀ x ∈ AuxNs4682 U ℚ_[l], w *ᵥ x ∈ AuxNs4682 U' ℚ_[l] := by
  refine aux_lem_9646 (P := (AuxNs4682 U' ℚ_[l]).comap w.mulVecLin) one_pos fun a m => ?_
  choose b aux_sym_8407 aux_sym_6691 using fun k => c (1 * l ^ k) (mul_pos one_pos (pp k)) a m
  rw [one_smul]
  exact (Submodule.closed_of_finiteDimensional (AuxNs4682 U' ℚ_[l])).mem_of_tendsto (tendsto_nhds_of_matrix_lem_5 (h 1 one_pos) aux_sym_6691)
    (Eventually.of_forall fun k => Submodule.subset_span ⟨_, aux_sym_8407 k, funext fun i => Rat.cast_intCast _⟩)
theorem eq_of_linear_map_lem_34 {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {A : AuxNs196 g ℤ} {d : ℕ} {a : aux_sym_3583 D.n ℤ} (h : aux_sym_345 A = (d : ℚ) • ρ (aux_sym_7755 a)) :
    aux_sym_3384 l A = (d : ℚ_[l]) • aux_sym_6249 ρ _ fun i => (a i : ℚ_[l]) := by
  rw [← eq_of_matrix_lem_277, show aux_sym_7081 A = _ from h, aux_eq_lem_9471, Rat.cast_natCast,
    show (fun i => (a i : ℚ_[l])) = fun i => (aux_sym_7755 a i : ℚ_[l]) from funext fun i => (Rat.cast_intCast _).symm, aux_eq_lem_6151]
  rfl
theorem aux_sym_10462 (hw : aux_sym_8736 u w) (hV : aux_sym_8736 v V) {ρ ρ' : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} (c : AuxNs339 u U U') {d : ℕ} (p : 0 < d)
    (H : ∀ N : ℕ, 0 < N → ∀ a b (A B : AuxNs196 g ℤ), aux_sym_7755 a ∈ U → aux_sym_7755 b ∈ U' → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) →
      aux_sym_345 A = (d : ℚ) • ρ (aux_sym_7755 a) → aux_sym_345 B = (d : ℚ) • ρ' (aux_sym_7755 b) → aux_sym_9078.AuxNs1940 N (v N * A) (B * v N)) :
    ∀ x ∈ AuxNs4682 U ℚ_[l], V * aux_sym_6249 ρ _ x = aux_sym_6249 ρ' _ (w *ᵥ x) * V := by
  obtain ⟨e, q, R⟩ := lt_of_linear_map_lem_4 ρ
  obtain ⟨e', q', R'⟩ := lt_of_linear_map_lem_4 ρ'
  refine aux_lem_9646 (P := LinearMap.eqLocus (LinearMap.mulLeft _ V ∘ₗ aux_sym_6249 ρ _) (LinearMap.mulRight _ V ∘ₗ aux_sym_6249 ρ' _ ∘ₗ w.mulVecLin))
    (mul_pos q q') fun a m => ?_
  change V * aux_sym_6249 ρ _ _ = aux_sym_6249 ρ' _ (w *ᵥ _) * V
  choose b aux_sym_8407 aux_sym_6691 using fun k => c (d * l ^ k) (mul_pos p (pp k)) a m
  obtain ⟨A, hA⟩ := R (e * e') d a (Dvd.intro _ rfl)
  choose B hB using fun k => R' (e * e') d (b k) (Dvd.intro_left _ rfl)
  have aux_sym_5404 : ∀ k i, ((d * l ^ k : ℕ) : ℤ) ∣ (u (d * l ^ k) *ᵥ (e * e') • a - (e * e') • b k) i := fun k i => by
    rw [mulVec_smul, ← smul_sub, Pi.smul_apply, nsmul_eq_mul]; exact (aux_sym_6691 k i).mul_left _
  have t := ((((aux_sym_6249 ρ' ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (tendsto_nhds_of_matrix_lem_5 (hw d p) aux_sym_5404)).const_smul (d : ℚ_[l])).mul hV.aux_sym_62
  have := aux_eq_lem_283 (A := fun k => v (l ^ k) * A) (B := fun k => B k * v (l ^ k))
    (by simp only [map_mul]; exact hV.aux_sym_62.mul_const _) (t.congr fun k => by rw [map_mul, eq_of_linear_map_lem_34 (hB k)]; rfl) fun k =>
      H _ (pp k) _ _ _ _ (by rw [aux_eq_lem_14988]; exact U.smul_mem _ m) (by rw [aux_eq_lem_14988]; exact U'.smul_mem _ (aux_sym_8407 k)) (aux_sym_5404 k) hA (hB k)
  rw [eq_of_linear_map_lem_34 hA, mul_smul_comm, smul_mul_assoc] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 p.ne') this
end

theorem aux_sym_4629 (a1 : aux_sym_9078.auxDef_7294) (a3 : aux_sym_9078.auxDef_798) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_5923 : auxDef_2904) (aux_sym_5630 : aux_sym_2902.auxDef_10222) (aux_sym_8374 : auxDef_8587) (S : aux_sym_10109) : aux_sym_6467 S := fun D g => by
  obtain ⟨ζ, aux_sym_2279, mk⟩ := aux_lem_19665 a1 g
  obtain ⟨_, aux_sym_8374⟩ := aux_sym_8374 D g
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (aux_sym_8421 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, aux_sym_10146⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, aux_sym_741, d, p, H⟩ := aux_sym_5923 S D g U ρ σ y y u τ τ' v un.re mu mv aux_sym_10146
  obtain ⟨u', mu', aux_sym_6253⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_step_56152, aux_sym_1850⟩, en⟩ := a3 g σ τ τ' v mv
  choose V aux_sym_9435 aux_sym_5670 _ using fun (l : ℕ) (_ : Fact l.Prime) => matrix_mem_lem_9 l mv.aux_sym_6375 h_step_56152.aux_sym_6375 aux_sym_1850
  choose w aux_sym_3055 aux_sym_2416 aux_sym_9490 using fun (l : ℕ) (_ : Fact l.Prime) =>
    matrix_mem_lem_9 l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 aux_sym_6253
  have c1 := aux_sym_5630 _ _ _ _ _ _ mu un.re.1
  have c2 := aux_sym_5630 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => mem_of_submodule_lem_114 (K := ℚ_[2]) (by
    have := aux_sym_1814 (aux_sym_2416 2 f) aux_sym_741 _ (aux_sym_1814 (aux_sym_9490 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := aux_sym_138 (V 2 f)
  have k : ∀ b ∈ aux_sym_4879 U ρ i, (∀ l h, (V l h).1 * aux_sym_4055 _ b = aux_sym_4055 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      aux_sym_4055 ℝ (γ.1 * b * γ⁻¹.1) * aux_sym_822 τ' = aux_sym_822 τ' * aux_sym_4055 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', aux_sym_5336, aux_sym_5555⟩ := en b ((aux_sym_8374 y U ρ τ i un).aux_sym_519 b m).1.symm
    rw [hγ b b' (aux_sym_3262 (aux_sym_5670 2 f) aux_sym_5336)]
    exact ⟨fun l h => aux_sym_3262 (aux_sym_5670 l h) aux_sym_5336, aux_sym_5555.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨aux_sym_9435 l h, aux_sym_3055 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨aux_sym_1814 (aux_sym_2416 l h) c1 x m, aux_sym_1814 (aux_sym_9490 l h) c2 x m⟩, aux_sym_10462 (aux_sym_2416 l h) (aux_sym_5670 l h) aux_sym_741 p H x m⟩⟩, v, mv⟩
  have e : aux_sym_92 (V 2 f)⁻¹.1 * aux_sym_92 (V 2 f).1 = 1 := by rw [← aux_lem_10103, Units.mul_inv, aux_lem_22058]
  rw [aux_eq_lem_12815, aux_eq_lem_12815, ← one_mul ((V 2 f).1 * _), ← one_mul (aux_sym_92 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_92 (V 2 f).1),
    aux_sym_5619 mv (aux_sym_5670 2 f), ← mul_assoc (aux_sym_92 (V 2 f).1), aux_eq_lem_2801 ((k b m).1 2 f) rfl rfl, mul_assoc]

end aux_sym_6671.aux_sym_4958.AuxNs2526
