import Proofs.Polynomial.PolyMatrixSubmoduleEq17
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyNeZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module Filter Topology aux_sym_6671.aux_sym_2902
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open E (AuxStruct297 AuxNs181 aux_sym_7106 aux_sym_274)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : MatrixSumStruct n}
abbrev aux_sym_10578 (l : ℕ) [Fact l.Prime] (A : aux_sym_9930 m n ℤ) : aux_sym_9930 m n ℚ_[l] := A.map Int.cast
def aux_sym_7292 (x : ℕ → aux_sym_9930 m n ℤ) (a : aux_sym_9930 m n ℚ_[l]) : Prop := Tendsto (fun j => aux_sym_10578 l (x j)) atTop (𝓝 a)
theorem aux_sym_17 (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem aux_eq_lem_6734 (A : aux_sym_9930 m n ℤ) (B : aux_sym_9930 n r ℤ) : aux_sym_10578 l (A * B) = aux_sym_10578 l A * aux_sym_10578 l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem aux_eq_lem_7853 : aux_sym_10578 l (1 : aux_sym_5046 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_2241 (A : aux_sym_9930 m n ℤ) : aux_sym_3042 ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = aux_sym_10578 l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem norm_le_lem_46 (A : aux_sym_9930 m n ℤ) (i j) : ‖aux_sym_10578 l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem norm_iff_lem_24 {j : ℕ} {A B : aux_sym_9930 m n ℤ} : aux_sym_2711 (l ^ j) A B ↔ ∀ p q, ‖(aux_sym_10578 l A - aux_sym_10578 l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (aux_sym_10578 l A - aux_sym_10578 l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, aux_sym_3308⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → aux_sym_9930 m n ℤ} {a b : aux_sym_9930 m n ℚ_[l]}
theorem aux_sym_6188 {f : ℕ → aux_sym_9930 m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem aux_decl_118 {K : Type} [NormedField K] {f : ℕ → aux_sym_9930 m n K} {g : ℕ → aux_sym_9930 n r K} {a : aux_sym_9930 m n K} {b : aux_sym_9930 n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem tendsto_nhds_of_norm_lem_2 {K : Type} [NormedField K] {f : ℕ → aux_sym_9930 m n K} {a : aux_sym_9930 m n K} (h : Tendsto f atTop (𝓝 a)) (v : aux_sym_3583 n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem aux_sym_7292.const (A : aux_sym_9930 m n ℤ) : aux_sym_7292 (fun _ => A) (aux_sym_10578 l A) := tendsto_const_nhds
theorem aux_sym_7292.mul {y : ℕ → aux_sym_9930 n r ℤ} {c : aux_sym_9930 n r ℚ_[l]} (h : aux_sym_7292 x a) (h' : aux_sym_7292 y c) : aux_sym_7292 (fun j => x j * y j) (a * c) :=
  (aux_decl_118 h h').congr fun _ => (aux_eq_lem_6734 _ _).symm
theorem aux_sym_7292.eq (h : aux_sym_7292 x a) (h' : aux_sym_7292 x' b) (c : ∀ j, aux_sym_2711 (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (aux_sym_6188 (h.sub h') p q).norm aux_sym_638 fun j => norm_iff_lem_24.1 (c j) p q))
theorem aux_sym_7292.aux_sym_3679 (h : aux_sym_7292 x a) {A : aux_sym_9930 m n ℤ} {j : ℕ} (c : ∀ i ≥ j, aux_sym_2711 (l ^ j) (x i) A) (p q) :
    ‖(a - aux_sym_10578 l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (aux_sym_6188 (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => norm_iff_lem_24.1 (c i u) p q⟩)
theorem aux_sym_7292.aux_sym_2926 (h : aux_sym_7292 x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (aux_sym_6188 h p q).norm fun _ => norm_le_lem_46 _ p q
theorem aux_exists_lem_420 (c : ∀ j, aux_sym_2711 (l ^ j) (x j) (x (j + 1))) : ∃ a : aux_sym_9930 m n ℚ_[l], aux_sym_7292 x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (aux_decl_167 (l := l))
    (f := fun j => aux_sym_10578 l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact norm_iff_lem_24.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem aux_lem_3447 (c : ∀ j, aux_sym_2711 (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, aux_sym_2711 (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact aux_sym_6933
  | succ i u ih => exact aux_lem_30736 (aux_lem_4726 (aux_sym_9260 (pow_dvd_pow l u) (c i))) ih
theorem aux_decl_296 {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem aux_sym_7292.aux_sym_41 {x : ℕ → aux_sym_5046 n ℤ} {g : aux_sym_5046 n ℚ_[l]} (h : aux_sym_7292 x g)
    (c : ∀ j a, aux_sym_2711 (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : aux_sym_10576 L g := fun y => by
  have e : ∀ i, g * aux_sym_5248 L ℚ_[l] (Pi.single i 1) = aux_sym_5248 L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (aux_sym_7292.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((aux_decl_296.tendsto _).comp (tendsto_nhds_of_norm_lem_2 h _)).congr fun j =>
      ((aux_eq_lem_10227 (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [aux_eq_lem_2050, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show aux_sym_10578 l (ad L ℤ (Pi.single i 1)) = _ from aux_eq_lem_10227 (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem aux_lem_30126 {K : Type} [NormedField K] (V : Submodule K (aux_sym_3583 n K)) : IsClosed (V : Set (aux_sym_3583 n K)) := by
  rw [show (V : Set (aux_sym_3583 n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem mem_of_submodule_tendsto_lem {K : Type} [NormedField K] {V : Submodule K (aux_sym_3583 n K)} {t : ℕ → K} {g : ℕ → aux_sym_5046 n K} {A : aux_sym_5046 n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : aux_sym_3583 n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (aux_lem_30126 V).mem_of_tendsto (tendsto_nhds_of_norm_lem_2 h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : aux_sym_5046 n ℚ_[l]} {a v : aux_sym_3583 n ℚ_[l]} {V : aux_sym_6650 n ℚ_[l]}
theorem aux_mem_lem_151 (h : aux_sym_5128 L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ aux_sym_9307 L V := aux_iff_lem_1782.2 fun v u => h.elim fun _ h => mem_of_submodule_tendsto_lem h.2 fun j =>
  sub_mem (aux_sym_10934 (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem aux_eq_zero_lem_641 (h : aux_sym_5128 L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => mem_of_submodule_tendsto_lem (V := ⊥) h.2 fun j => sub_eq_zero.2 (aux_sym_8818 k _)
theorem aux_lem_19059 (h : aux_sym_5128 L g a) (p : aux_sym_10576 L s) (i : s * s' = 1) : aux_sym_5128 L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.aux_eq_lem_13733 i]
  refine (aux_decl_118 (aux_decl_118 tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [aux_eq_lem_13971 i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem aux_lem_27474 {k : ℕ} (z : 0 < k) (h : aux_sym_5128 L (g ^ k) a) : aux_sym_5128 L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem aux_lem_26527 {L₁ : MatrixSumStruct m} {J} (p : J ∈ aux_sym_8060 L₁) {φ : aux_sym_9930 n m ℚ_[l]} {ψ : aux_sym_9930 m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : aux_sym_5046 m ℚ_[l]} (q : aux_sym_10576 L₁ g₁) (e : g * φ = φ * g₁)
    (h : aux_sym_5128 L g a) : ∃ a₁, aux_sym_5128 L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (aux_decl_118 h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (aux_decl_118 (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.PadicMatrixNs.aux_sym_1508 p _ _ _ (fun j => ⟨pow_ne_zero j aux_sym_7933, by
    rw [smul_inv_smul₀ (pow_ne_zero j aux_sym_7933), add_sub_cancel]; exact aux_lem_987 q _⟩) aux_sym_10808 h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (aux_decl_118 tendsto_const_nhds h2)⟩
theorem aux_lem_25151 (p : aux_sym_10576 L g) (i : s * g = 1) (b : aux_sym_8252 1 g) (b' : aux_sym_8252 1 s) : aux_sym_5717 L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem aux_lem_33421 {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : aux_sym_7106 (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ aux_sym_6612 aux_decl_167 (by omega)).trans_eq Padic.norm_p)
end

variable {D : AuxStruct54} {C : D.AuxNs171} {k k' : AuxStruct297} {y y' : aux_sym_3583 D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {g g' : aux_sym_5046 D.n ℚ_[l]}
theorem aux_exists_lem_238 (h : C.AuxNs1714 σ y y' u) : ∃ g : aux_sym_5046 D.n ℚ_[l], AuxNs6770 u g :=
  aux_exists_lem_420 fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (aux_sym_17 _) (pow_dvd_pow l j.le_succ)
theorem norm_le_lem_88 (h : C.AuxNs1714 σ y y' u) (t : AuxNs6770 u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : aux_sym_2711 N (u N) A) (p q) :
    ‖(g - aux_sym_10578 l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  aux_sym_7292.aux_sym_3679 t (fun i e => aux_lem_30736 (aux_lem_4726 (w _ _ (aux_sym_17 i) (pow_dvd_pow l e))) (aux_lem_30736 (w _ _ z d) (aux_sym_9260 d c))) p q
theorem aux_lem_134 (h : C.AuxNs1714 σ y y u) (i : ℕ) : C.AuxNs1714 (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def aux_sym_6952 : Set (aux_sym_5046 D.n ℚ_[l]) := {g | ∃ u, AuxNs181 C k y u ∧ AuxNs6770 u g}
theorem aux_mem_lem_2392 (h : y ∈ D.X) : 1 ∈ aux_sym_6952 l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) aux_eq_lem_9070).trans (one_mulVec y)).symm, fun _ _ => aux_sym_6933⟩⟩, aux_eq_lem_7853 (l := l) ▸ aux_sym_7292.const 1⟩
theorem aux_mem_lem_2042 (h : g ∈ aux_sym_6952 l C k y) (h' : g' ∈ aux_sym_6952 l C k y) : g * g' ∈ aux_sym_6952 l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, aux_sym_7292.mul c c'⟩
theorem aux_eq_lem_14744 (h : g ∈ aux_sym_6952 l C k y) : ∃ g' ∈ aux_sym_6952 l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := aux_exists_lem_238 (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((aux_sym_7292.mul c' c).eq (.const 1) fun j => e _ (aux_sym_17 j)).trans aux_eq_lem_7853⟩
theorem aux_lem_21427 (h : g ∈ aux_sym_6952 l C k y) : aux_sym_10576 D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  aux_sym_7292.aux_sym_41 c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (aux_sym_17 j) a).1
theorem aux_lem_3888 (h : g ∈ aux_sym_6952 l C k y) : aux_sym_5717 D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := aux_eq_lem_14744 h
  aux_lem_25151 (aux_lem_21427 h) i (aux_sym_7292.aux_sym_2926 h.choose_spec.2) (aux_sym_7292.aux_sym_2926 c')
theorem aux_lem_32218 (e : k ≤ k') (h : g ∈ aux_sym_6952 l C k' y) : g ∈ aux_sym_6952 l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem aux_lt_lem_54 (f : FiniteDimensional ℚ k') (h : g ∈ aux_sym_6952 l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ aux_sym_6952 l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, aux_lem_134 b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact aux_sym_7292.mul ih c
theorem aux_lt_lem_915 {ω : aux_sym_5046 D.n ℚ} (h : ω ∈ W.auxDef_2239 D) : ∃ (d : ℕ) (z : aux_sym_5046 D.n ℤ), 0 < d ∧ aux_sym_2902.aux_sym_3395 z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := aux_lt_lem_165 ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, aux_eq_lem_10227]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem aux_lem_3363 {x : ℕ → aux_sym_5046 D.n ℤ} (c : aux_sym_7292 x g) (h : ∀ z : aux_sym_5046 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, aux_sym_2711 (l ^ j) (x j * z) (z * x j)) : aux_sym_9993 D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := aux_lt_lem_915 w
  have := (c.mul (.const z)).eq ((aux_sym_7292.const z).mul c) (h z q)
  rw [← aux_eq_lem_2241, show z.map _ = _ from e, show aux_sym_3042 ℚ_[l] _ = _ from aux_eq_lem_5473 _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem aux_lem_11543 (aux_sym_3795 : auxDef_306) (h : g ∈ aux_sym_6952 l C k y) : aux_sym_9993 D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  aux_lem_3363 c fun z q j => aux_sym_3795 D C _ _ _ _ b z q _ (aux_sym_17 j)
theorem aux_sym_7292.on (h : aux_sym_7292 x a) (h' : aux_sym_7292 x' b) {U : aux_sym_5898 n} (c : ∀ A, aux_sym_7755 A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : aux_sym_3583 n ℚ} (m : t ∈ U) : a *ᵥ aux_sym_9275 t = b *ᵥ aux_sym_9275 t := by
  obtain ⟨d, A, -, p, e1, -⟩ := aux_lt_lem_566 t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • aux_sym_9275 t := funext fun i => by
    simpa [aux_sym_7755, aux_sym_9275] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have aux_sym_7858 : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at aux_sym_7858
  exact smul_right_injective _ (by simpa using p.ne') aux_sym_7858
theorem aux_eq_lem_15115 (t1 : auxDef_10135) (h : g ∈ aux_sym_6952 l C k y) {U : aux_sym_5898 D.n} (e : ∀ t ∈ U, aux_sym_8701 D y t) {t : aux_sym_3583 D.n ℚ} (m : t ∈ U) :
    g *ᵥ aux_sym_9275 t = aux_sym_9275 t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := aux_sym_7292.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (aux_sym_17 j)) m
  rwa [aux_eq_lem_7853, one_mulVec] at this
theorem aux_le_lem_10230 {V : aux_sym_6650 D.n ℚ_[l]} (h : ∀ ω ∈ W.auxDef_2239 D, ∀ g ∈ aux_sym_6952 l C k y, ∀ a, aux_sym_5128 D.L g a → aux_sym_274 ω *ᵥ a ∈ V) : aux_decl_27 l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem aux_mem_lem_15 {ω a} (w : ω ∈ W.auxDef_2239 D) (h : g ∈ aux_sym_6952 l C k y) (s : aux_sym_5128 D.L g a) : aux_sym_274 ω *ᵥ a ∈ aux_decl_27 l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ aux_sym_6952 l C k y) (s : aux_sym_5128 D.L g a) : a ∈ aux_decl_27 l C k y := by
  have := aux_mem_lem_15 (aux_sym_3892.1 (one_mem (aux_decl_138 D.L ℚ))) h s
  rwa [show aux_sym_274 1 = 1 from aux_eq_lem_9661, one_mulVec] at this
theorem aux_mem_lem_676 {ω} (w : ω ∈ W.auxDef_2239 D) : ∀ a ∈ aux_decl_27 l C k y, aux_sym_274 ω *ᵥ a ∈ aux_decl_27 l C k y :=
  aux_le_lem_10230 (V := (aux_decl_27 l C k y).comap (aux_sym_274 ω).mulVecLin) fun ω' w' g h a s => by
    have := aux_mem_lem_15 (aux_sym_3892.1 (mul_mem (aux_sym_3892.2 w) (aux_sym_3892.2 w'))) h s
    rwa [show aux_sym_274 _ = _ from eq_of_matrix_lem_643 _ _, ← mulVec_mulVec] at this
theorem aux_mem_lem_165 (aux_sym_3795 : auxDef_306) (h : g ∈ aux_sym_6952 l C k y) : ∀ a ∈ aux_decl_27 l C k y, g *ᵥ a ∈ aux_decl_27 l C k y :=
  aux_le_lem_10230 (V := (aux_decl_27 l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := aux_eq_lem_14744 h
    have := aux_mem_lem_15 w (aux_mem_lem_2042 (aux_mem_lem_2042 h h₁) m) (aux_lem_19059 s (aux_lem_21427 h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← aux_lem_11543 aux_sym_3795 h ω w, ← mulVec_mulVec] at this
theorem aux_le_lem_76 (aux_sym_3795 : auxDef_306) : aux_decl_27 l C k y ≤ aux_sym_9307 D.L (aux_decl_27 l C k y) := aux_le_lem_10230 fun ω w g h a s => aux_iff_lem_1782.2 fun b m => by
  rw [show ad D.L _ (aux_sym_274 ω *ᵥ a) *ᵥ b = _ from aux_eq_lem_12483 (aux_mem_lem_1184 (aux_sym_3892.2 w)) a b]
  exact aux_iff_lem_1782.1 (aux_mem_lem_151 s (aux_mem_lem_165 aux_sym_3795 h)) _ (aux_mem_lem_676 w b m)
theorem aux_le_lem_5210 (aux_sym_6360 : auxDef_13449) (f : FiniteDimensional ℚ k') : aux_decl_27 l C k y ≤ aux_decl_27 l C k' y := aux_le_lem_10230 fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := aux_lt_lem_54 f h
  obtain ⟨a', s'⟩ := (aux_sym_6360 _ D.L l _ ⟨_, D.mem⟩ (aux_lem_3888 h')).1
  obtain ⟨q, -, rfl⟩ := ((aux_sym_6360 _ D.L l _ ⟨_, D.mem⟩ (aux_lem_3888 h)).2 a' (aux_lem_27474 z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (aux_mem_lem_15 w h' s')
theorem norm_le_lem_80 {j : ℕ} (h : ∀ u, AuxNs181 C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ aux_sym_2711 N (u N) 1) (m : g ∈ aux_sym_6952 l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact aux_eq_lem_7853 (l := l) ▸ norm_le_lem_88 b c z d e p q

omit [Fact l.Prime]
theorem aux_lem_15314 (h : C.AuxStruct101 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.AuxStruct101 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem aux_sym_7599 {η η' : ℝ} (h : C.AuxNs211 k y η) (e : η ≤ η') : C.AuxNs211 k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem aux_exists_lem_182 (h : C.AuxStruct101 k y) : ∃ η, C.AuxNs211 k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.AuxNs712.aux_lem_16600 (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem aux_sym_9938 {M : ℕ} {γ : aux_sym_5527 D.n} (m : γ ∈ D.aux_sym_5807 M) (h : y ∈ D.X) : aux_sym_47 γ y ∈ D.X :=
  (((aux_lem_8125 D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem aux_lem_10944 {γ : aux_sym_5527 D.n} (m : γ ∈ D.aux_sym_5807 3) (h : C.AuxStruct101 k y) {η} (h' : C.AuxNs211 k y η) :
    C.AuxStruct101 k (aux_sym_47 γ y) ∧ C.AuxNs211 k (aux_sym_47 γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (aux_sym_9938 m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨aux_sym_9938 m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end aux_sym_6671.E7
