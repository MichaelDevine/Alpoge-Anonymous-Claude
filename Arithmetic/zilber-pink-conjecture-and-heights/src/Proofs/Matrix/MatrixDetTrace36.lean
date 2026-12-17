import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4804
open Matrix aux_sym_6671.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev aux_sym_2758 (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def aux_sym_6869 : (aux_sym_5046 n R × aux_sym_5046 n' R) →ₐ[R] aux_sym_5046 (n + n') R := (reindexAlgEquiv R R (aux_sym_2758 n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def aux_sym_5035 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (aux_sym_2758 n n').symm
theorem aux_eq_lem_16168 (p : aux_sym_5046 n R × aux_sym_5046 n' R) : aux_sym_6869 R p = reindex (aux_sym_2758 n n') (aux_sym_2758 n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem aux_sym_10721 (p : aux_sym_5046 n R × aux_sym_5046 n' R) (a b) : aux_sym_6869 R p (aux_sym_2758 n n' a) (aux_sym_2758 n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [aux_eq_lem_16168, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem aux_eq_lem_15578 (a) : aux_sym_5035 x x' (aux_sym_2758 n n' a) = Sum.elim x x' a := by simp only [aux_sym_5035, Function.comp_apply, Equiv.symm_apply_apply]
theorem aux_eq_lem_13111 {u v : Fin (n + n') → α} (h : ∀ a, u (aux_sym_2758 n n' (.inl a)) = v (aux_sym_2758 n n' (.inl a)))
    (h' : ∀ a, u (aux_sym_2758 n n' (.inr a)) = v (aux_sym_2758 n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (aux_sym_2758 n n').surjective i
  exacts [h a, h' a]
theorem aux_sym_1815 (u : Fin (n + n') → α) : ∃ x x', u = aux_sym_5035 x x' :=
  ⟨fun a => u (aux_sym_2758 n n' (.inl a)), fun a => u (aux_sym_2758 n n' (.inr a)), aux_eq_lem_13111 (fun _ => by rw [aux_eq_lem_15578]; rfl) fun _ => by rw [aux_eq_lem_15578]; rfl⟩
theorem aux_iff_lem_1301 : aux_sym_5035 x x' = aux_sym_5035 y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [aux_eq_lem_15578, Sum.elim_inl] using congrFun h (aux_sym_2758 n n' (.inl a)),
    funext fun a => by simpa only [aux_eq_lem_15578, Sum.elim_inr] using congrFun h (aux_sym_2758 n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem aux_eq_lem_10637 (f : α → β) : (fun i => f (aux_sym_5035 x x' i)) = aux_sym_5035 (fun i => f (x i)) fun i => f (x' i) :=
  aux_eq_lem_13111 (fun _ => by simp only [aux_eq_lem_15578, Sum.elim_inl]) fun _ => by simp only [aux_eq_lem_15578, Sum.elim_inr]
end
variable (R) in
def linearMapDef_122 : (aux_sym_3583 n R × aux_sym_3583 n' R) →ₗ[R] aux_sym_3583 (n + n') R where
  toFun p := aux_sym_5035 p.1 p.2
  map_add' _ _ := aux_eq_lem_13111 (fun _ => by simp only [Pi.add_apply, aux_eq_lem_15578]; rfl) fun _ => by simp only [Pi.add_apply, aux_eq_lem_15578]; rfl
  map_smul' c p := (aux_eq_lem_10637 p.1 p.2 (c • ·)).symm
variable (x y : aux_sym_3583 n R) (x' y' : aux_sym_3583 n' R) (p : aux_sym_5046 n R × aux_sym_5046 n' R)
theorem aux_eq_zero_lem_1992 : aux_sym_5035 (0 : aux_sym_3583 n R) (0 : aux_sym_3583 n' R) = 0 := (linearMapDef_122 R).map_zero
theorem aux_eq_lem_2964 : aux_sym_5035 x x' - aux_sym_5035 y y' = aux_sym_5035 (x - y) (x' - y') := ((linearMapDef_122 R).map_sub (x, x') (y, y')).symm
theorem aux_eq_lem_12788 : aux_sym_5035 x x' ⬝ᵥ aux_sym_5035 y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (aux_sym_2758 n n').sum_comp, aux_eq_lem_15578, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem aux_eq_lem_2886 : aux_sym_6869 R p *ᵥ aux_sym_5035 x x' = aux_sym_5035 (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine aux_eq_lem_13111 (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (aux_sym_2758 n n').sum_comp, aux_eq_lem_15578, aux_sym_10721, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem aux_injective_lem_315 : Function.Injective (aux_sym_6869 R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (aux_sym_2758 n n') (aux_sym_2758 n n')).injective h); Prod.ext e.1 e.2.2.2
theorem det_eq_lem_39 : (aux_sym_6869 R p).det = p.1.det * p.2.det := by rw [aux_eq_lem_16168, det_reindex_self, det_fromBlocks_zero₂₁]
theorem trace_eq_lem_42 : (aux_sym_6869 R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (aux_sym_2758 n n').sum_comp, aux_sym_10721, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem aux_eq_lem_7659 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (aux_sym_6869 R p).map f = aux_sym_6869 S (p.1.map f, p.2.map f) := by
  rw [aux_eq_lem_16168, aux_eq_lem_16168, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem aux_lem_19878 (M : Fin n → aux_sym_5046 n R) (M' : Fin n' → aux_sym_5046 n' R) :
    ∑ k, aux_sym_5035 x x' k • aux_sym_5035 (fun a => aux_sym_6869 R (M a, 0)) (fun b => aux_sym_6869 R (0, M' b)) k = aux_sym_6869 R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (aux_sym_2758 n n').sum_comp, aux_eq_lem_15578, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem aux_lem_32344 (j) : (fun k => aux_sym_6869 R p k (aux_sym_2758 n n' j)) =
    aux_sym_5035 (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  aux_eq_lem_13111 (fun _ => by rw [aux_sym_10721, aux_eq_lem_15578]; rfl) fun _ => by rw [aux_sym_10721, aux_eq_lem_15578]; rfl
theorem aux_eq_lem_2076 {g : aux_sym_5046 (n + n') R} (h : g * aux_sym_6869 R (1, 0) = aux_sym_6869 R (1, 0) * g) : ∃ p, g = aux_sym_6869 R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (aux_sym_2758 n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (aux_sym_2758 n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem aux_iff_lem_1437 (p : aux_sym_5046 n ℝ × aux_sym_5046 n' ℝ) : (aux_sym_6869 ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (aux_sym_6869 ℝ p)ᴴ = aux_sym_6869 ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [aux_eq_lem_16168, aux_eq_lem_16168, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, aux_injective_lem_315.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [aux_eq_lem_2886, aux_eq_lem_12788] using h.2 (x := aux_sym_5035 v 0) fun z => e ((aux_iff_lem_1301 _ _ _ _).1 (z.trans aux_eq_zero_lem_1992.symm)).1
  · simpa [aux_eq_lem_2886, aux_eq_lem_12788] using h.2 (x := aux_sym_5035 0 v) fun z => e ((aux_iff_lem_1301 _ _ _ _).1 (z.trans aux_eq_zero_lem_1992.symm)).2
  · obtain ⟨v, w, rfl⟩ := aux_sym_1815 u
    rw [aux_eq_lem_2886, aux_eq_lem_12788]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, aux_eq_zero_lem_1992])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def aux_sym_1102 (L : MatrixSumStruct n) (L' : MatrixSumStruct n') : MatrixSumStruct (n + n') where
  c := aux_sym_5035 (fun a => aux_sym_6869 ℤ (L.c a, 0)) fun b => aux_sym_6869 ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (aux_sym_2758 n n').surjective i
    obtain ⟨j, rfl⟩ := (aux_sym_2758 n n').surjective j
    obtain ⟨k, rfl⟩ := (aux_sym_2758 n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [aux_eq_lem_15578, Sum.elim_inl, Sum.elim_inr, aux_sym_10721] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (aux_sym_2758 n n').surjective i
    obtain ⟨j, rfl⟩ := (aux_sym_2758 n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [aux_eq_lem_15578, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (aux_lem_32344 (R := ℤ) (n := n) (n' := n') p j) k, aux_lem_19878,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : MatrixSumStruct n} {L' : MatrixSumStruct n'}
theorem aux_eq_lem_1883 : ad (aux_sym_1102 L L') R (aux_sym_5035 x x') = aux_sym_6869 R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← aux_lem_19878]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (aux_eq_lem_10637 _ _ fun A : aux_sym_5046 (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [aux_eq_lem_7659 _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem aux_eq_lem_12990 : aux_sym_9261 (aux_sym_1102 L L') R = aux_sym_6869 R (aux_sym_9261 L R, aux_sym_9261 L' R) := aux_lem_10768 fun u v => by
  obtain ⟨a, a', rfl⟩ := aux_sym_1815 u
  obtain ⟨b, b', rfl⟩ := aux_sym_1815 v
  rw [trace_eq_lem_82, aux_eq_lem_2886, aux_eq_lem_12788, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_1883, aux_eq_lem_1883, ← map_mul, trace_eq_lem_42]
  rfl
theorem aux_sym_10293 (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : aux_sym_5035 x x' ∈ aux_sym_8060 (aux_sym_1102 L L') ↔ x ∈ aux_sym_8060 L ∧ x' ∈ aux_sym_8060 L' := by
  simp only [aux_sym_8060, Set.mem_ofPred_eq]
  rw [aux_eq_lem_1883, aux_eq_lem_12990, ← map_one (aux_sym_6869 ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    aux_injective_lem_315.eq_iff, aux_iff_lem_1437, Prod.ext_iff]
  exact and_and_and_comm

def aux_sym_2382 (D D' : AuxStruct54) : AuxStruct54 := ⟨D.n + D'.n, aux_sym_1102 D.L D'.L, aux_sym_5035 D.y₀ D'.y₀, (aux_sym_10293 _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : AuxStruct54}
theorem aux_iff_lem_1557 (x : aux_sym_3583 D.n ℝ) (x' : aux_sym_3583 D'.n ℝ) : aux_sym_5035 x x' ∈ (aux_sym_2382 D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : AuxStruct54 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : AuxStruct54 => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : AuxStruct54) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ aux_sym_8060 D.L, ∀ b ∈ aux_sym_8060 D'.L, Sum.elim a b ∘ f ∈ aux_sym_8060 F.L) → aux_sym_5035 x x' ∈ (aux_sym_2382 D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (aux_sym_2382 D D')).image (fun u : aux_sym_3583 (D.n + D'.n) ℝ => fun a => u (aux_sym_2758 _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => aux_eq_lem_15578 _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := aux_sym_1815 (n := D.n) (n' := D'.n) u
        have := (aux_sym_10293 a b).1 (aux_sym_122.aux_sym_4841 hu)
        simp only [aux_eq_lem_15578]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => aux_eq_lem_15578 _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (linearMapDef_122 ℝ) (linearMapDef_122 ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (aux_sym_10293 _ _).2 ⟨aux_sym_122.aux_sym_4841 hu.1, aux_sym_122.aux_sym_4841 hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem aux_iff_lem_1853 (D D' : AuxStruct54) : ∃ (E : AuxStruct54) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨aux_sym_2382 D D', aux_sym_2758 _ _, fun _ _ x x' => aux_eq_lem_1883 x x', aux_iff_lem_1557⟩

def aux_sym_352 (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') : aux_sym_5527 (n + n') := ⟨aux_sym_6869 ℤ (γ.1, δ.1), aux_sym_6869 ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (aux_sym_6869 ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (aux_sym_6869 ℤ)⟩
theorem aux_lem_32126 (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') : (aux_sym_352 γ δ).1.map (Int.cast : ℤ → R) =
    aux_sym_6869 R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := aux_eq_lem_7659 _ _ Int.cast_zero
theorem aux_eq_lem_1239 (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') (x : aux_sym_3583 n ℝ) (x' : aux_sym_3583 n' ℝ) : aux_sym_47 (aux_sym_352 γ δ) (aux_sym_5035 x x') = aux_sym_5035 (aux_sym_47 γ x) (aux_sym_47 δ x') := by
  rw [aux_sym_47, aux_lem_32126, aux_eq_lem_2886]; rfl
theorem aux_iff_lem_1361 (M : ℕ) (γ : aux_sym_5527 n) (δ : aux_sym_5527 n') : aux_sym_2711 M (aux_sym_352 γ δ).1 1 ↔ aux_sym_2711 M γ.1 1 ∧ aux_sym_2711 M δ.1 1 := by
  have e : (aux_sym_352 γ δ).1 - 1 = aux_sym_6869 ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (aux_sym_6869 ℤ)]; exact (map_sub (aux_sym_6869 ℤ) (γ.1, δ.1) 1).symm
  simp only [aux_sym_2711, e, (aux_sym_2758 n n').surjective.forall, aux_sym_10721, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem aux_iff_lem_1739 (γ : aux_sym_5527 D.n) (δ : aux_sym_5527 D'.n) :
    auxDef_4889 (aux_sym_2382 D D').L (aux_sym_2382 D D').y₀ (aux_sym_352 γ δ) ↔ auxDef_4889 D.L D.y₀ γ ∧ auxDef_4889 D'.L D'.y₀ δ := by
  have m := fun D : AuxStruct54 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, aux_sym_6869 ℤ (γ.1, δ.1) * ad (aux_sym_1102 D.L D'.L) ℤ (aux_sym_5035 a b) = ad (aux_sym_1102 D.L D'.L) ℤ (aux_sym_6869 ℤ (γ.1, δ.1) *ᵥ aux_sym_5035 a b) * aux_sym_6869 ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [aux_eq_lem_2886, aux_eq_lem_1883, aux_eq_lem_1883, ← map_mul, ← map_mul, aux_injective_lem_315.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, aux_sym_5035 a b ∈ aux_sym_47 (aux_sym_352 γ δ) '' (aux_sym_2382 D D').X ↔ a ∈ aux_sym_47 γ '' D.X ∧ b ∈ aux_sym_47 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := aux_sym_1815 (n := D.n) (n' := D'.n) u
      rw [aux_eq_lem_1239, aux_iff_lem_1301] at e
      exact ⟨⟨v, ((aux_iff_lem_1557 v w).1 hu).1, e.1⟩, w, ((aux_iff_lem_1557 v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, aux_sym_6589, rfl⟩, w, hw, rfl⟩
      exact ⟨aux_sym_5035 v w, (aux_iff_lem_1557 v w).2 ⟨aux_sym_6589, hw⟩, aux_eq_lem_1239 γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (aux_iff_lem_1557 a b)
    have aux_sym_3336 := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, aux_sym_3336.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨aux_sym_3336.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := aux_sym_1815 (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := aux_sym_1815 (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (aux_iff_lem_1557 a b).symm
theorem aux_eq_lem_11542 {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) {ε g g' : aux_sym_5046 n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : aux_sym_10576 L g) (e : g * g' = 1) (c : aux_sym_2711 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (aux_sym_7755 u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, aux_sym_7755, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (aux_injective_lem_139 aux_sym_5952 (a₁ := aux_sym_7755 u) (a₂ := aux_sym_7755 v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.aux_eq_lem_13733 e, (hε _).2, (hg.aux_decl_130 e).aux_eq_lem_13733 e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have aux_sym_8728 : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 aux_sym_8728
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have aux_sym_3308 : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, aux_sym_8728]⟩
  ext i j
  obtain ⟨B, hB⟩ := aux_sym_3308 (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem aux_iff_lem_81 (lv : F.aux_sym_3085) {M : ℕ} (h3 : 3 ∣ M) (γ : aux_sym_5527 (D.n + D'.n)) :
    γ ∈ (aux_sym_2382 D D').aux_sym_5807 M ↔ ∃ α ∈ D.aux_sym_5807 M, ∃ β ∈ D'.aux_sym_5807 M, γ = aux_sym_352 α β := by
  have k : ∀ α β, aux_sym_352 α β ∈ (aux_sym_2382 D D').aux_sym_5807 M ↔ α ∈ D.aux_sym_5807 M ∧ β ∈ D'.aux_sym_5807 M := fun α β =>
    (((lv (aux_sym_2382 D D') M).1 _).trans ((and_congr (aux_iff_lem_1739 α β) (aux_iff_lem_1361 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : aux_sym_5527 (D.n + D'.n), γ ∈ (aux_sym_2382 D D').aux_sym_5807 M → ∃ p, γ.1 = aux_sym_6869 ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (aux_sym_2382 D D') M).1 γ).1 h
    refine aux_eq_lem_2076 (aux_eq_lem_11542 (L := aux_sym_1102 D.L D'.L) (aux_sym_2382 D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := aux_sym_1815 u
    simp only [aux_eq_lem_2886, aux_eq_lem_1883, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, aux_eq_zero_lem_1359, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((aux_sym_2382 D D').aux_sym_5807 M).inv_mem h)
  have e1 : p * q = 1 := aux_injective_lem_315 (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := aux_injective_lem_315 (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = aux_sym_352 ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end aux_sym_6671.aux_sym_4804
