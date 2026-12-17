import Proofs.NumberField.NumberFieldMatrixDet60
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs6770
open Matrix Filter
open L (aux_sym_10576 aux_sym_4674 aux_lem_3956 aux_sym_5248)
open aux_sym_2639 (aux_sym_96 auxDef_8316)
open aux_sym_10278 (aux_sym_9701)
section
variable {n : ℕ} {L : MatrixSumStruct n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def aux_sym_529 {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem submodule_le_lem_33 [CharZero K] {U : aux_sym_5898 n} {P : Submodule K (aux_sym_3583 n K)} (h : ∀ a, aux_sym_7755 a ∈ U → aux_sym_529 K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (aux_sym_3583 n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : aux_sym_7755 a = (d : ℚ) • x := funext e
  have e2 : aux_sym_529 K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [aux_sym_529] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem eq_of_linear_map_lem_48 [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : aux_sym_3583 n K →ₗ[K] M) (h : ∀ a, f (aux_sym_529 K a) = f' (aux_sym_529 K a)) (x) :
    f x = f' x := submodule_le_lem_33 (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (aux_sym_4674.2 fun _ => trivial)
theorem aux_eq_lem_10227 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : aux_sym_3583 n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem aux_eq_lem_6535 (R : Type) [CommRing R] (a : aux_sym_3583 n ℤ) : ad L R (aux_sym_529 R a) = aux_sym_7081 R (ad L ℤ a) := aux_eq_lem_10227 (Int.castRingHom R) a
theorem aux_lem_29046 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    aux_sym_7081 R (A * B) = aux_sym_7081 R A * aux_sym_7081 R B := Matrix.map_mul (f := Int.castRingHom R)
theorem aux_lem_13290 {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (aux_sym_7081 K A).map κ = aux_sym_7081 K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem eq_of_matrix_ring_hom_lem_7 {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ aux_sym_529 K' x = κ ∘ (A *ᵥ aux_sym_529 K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, aux_sym_529]
theorem eq_of_matrix_ring_hom_lem_29 {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * aux_sym_7081 K A) *ᵥ aux_sym_529 K x = (aux_sym_7081 K B * g) *ᵥ aux_sym_529 K x) : g'.map κ *ᵥ aux_sym_7081 K' A *ᵥ aux_sym_529 K' x = aux_sym_7081 K' B *ᵥ g.map κ *ᵥ aux_sym_529 K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← aux_lem_13290 κ A, ← aux_lem_13290 κ B, ← Matrix.map_mul, ← Matrix.map_mul, eq_of_matrix_ring_hom_lem_7, eq_of_matrix_ring_hom_lem_7, e]
theorem aux_lem_1673 [CharZero K] {A : aux_sym_5046 n K} (h : ∀ a, A * ad L K (aux_sym_529 K a) = ad L K (A *ᵥ aux_sym_529 K a) * A) : aux_sym_10576 L A :=
  eq_of_linear_map_lem_48 (LinearMap.mulLeft K A ∘ₗ aux_sym_5248 L K) (LinearMap.mulRight K A ∘ₗ aux_sym_5248 L K ∘ₗ A.mulVecLin) h
theorem aux_lem_21472 [CharZero K] {A : aux_sym_5046 n K} (h : ∀ a, A * aux_sym_7081 K (ad L ℤ a) = aux_sym_7081 K (ad L ℤ a) * A) : A ∈ aux_sym_5619 L K :=
  eq_of_linear_map_lem_48 (LinearMap.mulLeft K A ∘ₗ aux_sym_5248 L K) (LinearMap.mulRight K A ∘ₗ aux_sym_5248 L K) fun a => by
    have := h a
    rwa [← aux_eq_lem_6535] at this
theorem mem_of_submodule_lem_59 [CharZero K] {P : Submodule K (aux_sym_5046 n K)} (h : ∀ z : aux_sym_5046 n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → aux_sym_7081 K z ∈ P) :
    ∀ z ∈ aux_sym_5619 L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (aux_sym_529 K a)) i j)
      simp only [aux_eq_lem_6535, Matrix.mul_apply, map_sum, aux_sym_7081, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show aux_sym_7081 K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [aux_sym_7081] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem aux_eq_lem_9180 [CharZero K] {A : aux_sym_5046 n K} (h : ∀ z : aux_sym_5046 n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → aux_sym_7081 K z * A = A * aux_sym_7081 K z) :
    ∀ z ∈ aux_sym_5619 L K, z * A = A * z := mem_of_submodule_lem_59 (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem aux_iff_lem_396 {S : Set (aux_sym_5046 n K)} : g ∈ aux_decl_411 S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem aux_iff_lem_665 {x : aux_sym_3583 n K} : g ∈ aux_decl_371 x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem aux_iff_lem_718 : g ∈ G L K ↔ aux_sym_10576 L g.1 ∧ ∀ z ∈ aux_sym_5619 L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.aux_decl_130 g.mul_inv⟩, aux_iff_lem_396.2 h.2⟩⟩
theorem aux_sym_5801 [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine aux_iff_lem_718.2 ⟨aux_lem_1673 (A := g.1.map κ) fun a => ?_, aux_eq_lem_9180 (A := g.1.map κ) fun z m => ?_⟩
  · rw [eq_of_matrix_ring_hom_lem_7, aux_eq_lem_10227, aux_eq_lem_6535, ← aux_lem_13290 κ, ← Matrix.map_mul, ← Matrix.map_mul, ← aux_eq_lem_6535, (aux_iff_lem_718.1 h).1]
  · rw [← aux_lem_13290 κ, ← Matrix.map_mul, ← Matrix.map_mul, (aux_iff_lem_718.1 h).2 _ (aux_lem_21472 fun a => by rw [← aux_lem_29046, ← aux_lem_29046, m])]
theorem aux_lem_18241 {v : Val K} {A : aux_sym_5046 n K} (h : aux_sym_8736 v 1 A) : aux_sym_8736 v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (aux_lem_25994 i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem aux_sym_115 {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem aux_sym_8430 {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem aux_sym_6326 {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def AuxNs283 (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem AuxNs283.aux_decl_314 (h : AuxNs283 x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : AuxNs283 x w := fun N p =>
  aux_sym_6326 (h N p) (aux_sym_115 (e N p)) (by push_cast; ring)
theorem AuxNs283.eq (h : AuxNs283 x u) (h' : AuxNs283 y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := aux_sym_8430 (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (aux_sym_6326 (h.aux_decl_314 e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem AuxNs283.aux_sym_62 (h : AuxNs283 x u) : ‖x‖ ≤ 1 :=
  aux_sym_6326 ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem aux_decl_651 (z : ℤ) : AuxNs283 (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem AuxNs283.mul (h : AuxNs283 x u) (h' : AuxNs283 y w) : AuxNs283 (x * y) fun N => u N * w N := fun N p =>
  aux_sym_6326 (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.aux_sym_62).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem AuxNs283.aux_sym_39 [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, AuxNs283 (x i) (u i)) : AuxNs283 (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem aux_exists_lem_156 (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], AuxNs283 x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact aux_sym_115 (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := aux_sym_8430 (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact aux_sym_6326 (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def aux_sym_3574 (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, AuxNs283 (x i) fun N => u N i
def aux_sym_998 (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, AuxNs283 (A i j) fun N => u N i j
theorem of_matrix_lem_211 (A : Matrix a b ℤ) : aux_sym_998 (aux_sym_7081 ℚ_[l] A) fun _ => A := fun _ _ => aux_decl_651 _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem aux_sym_998.eq (h : aux_sym_998 A s) (h' : aux_sym_998 A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem aux_sym_998.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : aux_sym_998 A s) (h' : aux_sym_998 B t) : aux_sym_998 (A * B) fun N => s N * t N :=
  fun i j => AuxNs283.aux_sym_39 fun k => (h i k).mul (h' k j)
theorem aux_sym_998.aux_sym_317 [Fintype b] (h : aux_sym_998 A s) (z : b → ℤ) : aux_sym_3574 (A *ᵥ aux_sym_529 _ z) fun N => s N *ᵥ z :=
  fun i => AuxNs283.aux_sym_39 fun k => (h i k).mul (aux_decl_651 (z k))
theorem aux_sym_3574.ad {n : ℕ} (L : MatrixSumStruct n) {x : aux_sym_3583 n ℚ_[l]} {u} (h : aux_sym_3574 x u) : aux_sym_998 (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [aux_sym_6671.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact AuxNs283.aux_sym_39 fun k => (h k).mul (aux_decl_651 _)
end

variable {D D' : AuxStruct54} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → aux_sym_5046 D.n ℤ} {ρ' : Γ → ℕ → aux_sym_5046 D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* aux_sym_9710 D.n l} {h_step_25787 : Γ →* aux_sym_9710 D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : aux_sym_96 D ρ) : ∃ ϱ : Γ →* aux_sym_9710 D.n l, aux_sym_7591 ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], AuxNs283 x fun N => ρ g N i j := fun g i j => aux_exists_lem_156 fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → aux_sym_5046 D.n ℚ_[l], ∀ g, aux_sym_998 (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : aux_sym_7081 ℚ_[l] (1 : aux_sym_5046 D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* aux_sym_5046 D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (of_matrix_lem_211 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, aux_sym_8736 (aux_sym_10744 l) 1 (m g) ∧ aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).aux_sym_62, fun i j => by
    rw [abs_norm, ← o]
    exact (aux_sym_6326 (hm g i j 3 three_pos) (aux_sym_115 ((h g).1 i j)) (by
      simp only [aux_sym_7081, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨aux_iff_lem_718.2 ⟨aux_lem_1673 (A := m g) fun a => ?_, aux_eq_lem_9180 (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [aux_eq_lem_6535]
    exact ((hm g).mul (of_matrix_lem_211 _)).eq ((((hm g).aux_sym_317 a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (of_matrix_lem_211 z)).eq ((of_matrix_lem_211 z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : aux_sym_7591 ρ ϱ) (v : aux_sym_360 l) (g : Γ) {U : aux_sym_5898 D.n}
include h
theorem aux_decl_43 : aux_sym_998 (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : aux_sym_8736 v.toVal 1 (aux_sym_3824 v (ϱ g)).1 := fun i j => (v.nm _).trans_le (aux_decl_43 h g i j).aux_sym_62
theorem aux_sym_6806 : aux_sym_3824 v (ϱ g) ∈ aux_sym_10459 D.L v.toVal 1 := by
  have k : ∀ g, aux_sym_8736 v.toVal 1 (aux_sym_3824 v (ϱ g)).1 ∧ aux_sym_8736 v.toVal |1| ((aux_sym_3824 v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact aux_lem_18241 (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨aux_sym_5801 v.κ (h g).1.1, k g, this⟩
theorem aux_sym_35 (f : auxDef_8316 U (ρ g)) : ∀ a ∈ aux_sym_13 U, (aux_sym_3824 v (ϱ g)).1 *ᵥ a = a :=
  submodule_le_lem_33 (K := ℂ) (P := (aux_sym_3824 v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (eq_of_matrix_ring_hom_lem_7 v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((aux_decl_43 h g).aux_sym_317 a i).eq (aux_decl_651 (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem aux_sym_1814 (f : AuxNs339 (ρ g) U U) : ∀ a ∈ aux_sym_13 U, (aux_sym_3824 v (ϱ g)).1 *ᵥ a ∈ aux_sym_13 U :=
  submodule_le_lem_33 (K := ℂ) (P := (aux_sym_13 U).comap (aux_sym_3824 v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ aux_sym_529 _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (aux_sym_3583 D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := aux_sym_8430 (l := l) e
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨aux_sym_7755 b, aux_sym_8407, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact aux_sym_6326 ((aux_decl_43 h g).aux_sym_317 a i N p) (aux_sym_115 (aux_sym_6691 i)) (by simp [aux_sym_7755])
    show (ϱ g).1.map v.κ *ᵥ aux_sym_529 ℂ a ∈ aux_sym_13 U
    rw [eq_of_matrix_ring_hom_lem_7]
    exact aux_lem_3956.2 fun φ => aux_sym_4674.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem aux_sym_3262 (h' : aux_sym_7591 ρ' h_step_25787) {β} (f : aux_sym_2902.matrixDef_261 (ρ g) (ρ' g) U β β) :
    ∀ a ∈ aux_sym_13 U, (aux_sym_3824 v (h_step_25787 g)).1 *ᵥ aux_sym_9701 β *ᵥ a = aux_sym_9701 β *ᵥ (aux_sym_3824 v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, aux_sym_8407, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → aux_sym_7081 ℂ A = (d : ℂ) • aux_sym_9701 β := fun A e =>
    Matrix.ext fun i j => by simpa [aux_sym_7081, aux_sym_9701] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine submodule_le_lem_33 (K := ℂ) (P := ((aux_sym_3824 v (h_step_25787 g)).1.mulVecLin ∘ₗ (aux_sym_9701 β).mulVecLin).eqLocus
    ((aux_sym_9701 β).mulVecLin ∘ₗ (aux_sym_3824 v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((h_step_25787 g).1 * aux_sym_7081 _ A) *ᵥ aux_sym_529 _ a = (aux_sym_7081 _ B * (ϱ g).1) *ᵥ aux_sym_529 ℚ_[l] a := funext fun i =>
    (((aux_decl_43 h' g).mul (of_matrix_lem_211 A)).aux_sym_317 a i).eq (((of_matrix_lem_211 B).mul (aux_decl_43 h g)).aux_sym_317 a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := eq_of_matrix_ring_hom_lem_29 v.κ e
  rw [k A a1, k B aux_sym_8407, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem aux_decl_25 : AuxNs5132 := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨aux_sym_6806 h v g, fun _ =>
  ⟨fun f a m => aux_iff_lem_665.2 (aux_sym_35 h v g f a m), aux_sym_1814 h v g, fun _ _ _ _ h' f => aux_sym_3262 h v g h' f⟩⟩⟩
end aux_sym_6671.aux_sym_6929.AuxNs6770
