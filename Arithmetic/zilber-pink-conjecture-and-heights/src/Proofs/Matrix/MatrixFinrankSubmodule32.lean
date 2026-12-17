import Proofs.Matrix.MatrixFinrankSubmoduleEq8

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.B
open Matrix Module aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def aux_sym_8463 (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem aux_sym_1009 (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem finrank_sum_le_of_submodule_lem [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := aux_sym_1009 S f
  have e2 := aux_sym_1009 S p
  have aux_sym_7858 := aux_sym_1009 (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have aux_sym_755 := (S.map p).finrank_le
  have aux_sym_6595 := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have aux_sym_8197 := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at aux_sym_8197
  omega
end

variable {E F : AuxStruct54} {q : (Fin j → aux_sym_3583 E.n ℚ) →ₗ[ℚ] aux_sym_3583 F.n ℚ} {t : (Fin j → aux_sym_3583 E.n ℝ) →ₗ[ℝ] aux_sym_3583 F.n ℝ} {y : Fin j → aux_sym_3583 E.n ℝ}
theorem aux_eq_lem_3913 {R : Type} [CommRing R] (y : Fin j → aux_sym_3583 E.n R) (i : Fin j) (b : aux_sym_3583 E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem aux_mem_lem_2429 {U : aux_sym_5898 E.n} {y : aux_sym_3583 E.n ℝ} (h : E.aux_sym_5787 U y) : ∀ a ∈ E.aux_decl_364 y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : aux_sym_5898 E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [aux_sym_5935, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [aux_eq_zero_lem_1359, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [aux_sym_8511, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.aux_decl_364 y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, aux_lem_33201.2 fun φ u v => aux_eq_lem_3564 φ y u ▸ aux_lem_33201.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (aux_sym_211 x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure aux_sym_2064 : Prop where
  inj : Function.Injective t
  aux_sym_9084 : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  aux_sym_1028 : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  aux_sym_8218 : ∀ a, aux_sym_8218 (q a) = t fun i => aux_sym_8218 (a i)
variable (h : aux_sym_2064 q t)
include h
theorem aux_sym_2064.aux_sym_347 {U : aux_sym_5898 F.n} (o : F.aux_sym_5787 U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.aux_sym_5787 k (y i) ∧ ∀ w, w ∈ aux_sym_4713 k ↔ t (Pi.single i w) ∈ aux_sym_4713 U := by
  have e : ∀ w, w ∈ aux_sym_4713 (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => aux_sym_3583 E.n ℚ) i)) ↔ t (Pi.single i w) ∈ aux_sym_4713 U := fun w => by
    rw [aux_lem_33201, aux_lem_33201]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : aux_sym_3583 E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.aux_sym_9084, aux_eq_lem_3913, Pi.single_eq_same] at this
  · rw [← aux_eq_lem_3913, ← h.aux_sym_1028]
    exact aux_sym_10238 o.2.2 _ ((e _).1 (aux_sym_7515 u))
theorem aux_sym_2064.up {U : aux_sym_5898 E.n} (o : ∀ i, E.aux_sym_5787 U (y i)) (d : ∀ i k, y i - y k ∈ aux_sym_4713 U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.aux_sym_5355 (U ⊓ E.aux_decl_364 (y i)) (y i) := by
  have a := fun i => aux_lem_32166 (o i).1
  have aux_sym_5336 : F.aux_decl_364 (t y) ≤ (aux_sym_8463 (fun i => E.aux_decl_364 (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.aux_sym_9084 b c).symm⟩
    have := sub_mem (aux_mem_lem_2429 (o k) _ (u k).1 _ ((v i).2 k)) (aux_mem_lem_2429 (o i) _ (v i).1 _ ((u i).2 k))
    rwa [aux_eq_lem_10312 (c i), aux_sym_6328, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    aux_lem_33201.2 fun φ => ⟨_, fun i => ⟨aux_lem_33201.1 (a i).2.2 φ, fun k => by
      convert aux_lem_33201.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have aux_sym_5555 : aux_sym_4713 (F.aux_decl_364 (t y)) ≤ (aux_sym_8463 (fun i => aux_sym_4713 (E.aux_decl_364 (y i))) (aux_sym_4713 U)).map t := aux_lem_31391.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := aux_sym_5336 u
    refine ⟨_, fun i => ⟨aux_sym_7515 (v i).1, fun k => ?_⟩, (h.aux_sym_8218 b).symm⟩
    convert aux_sym_7515 ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := finrank_sum_le_of_submodule_lem ((aux_sym_4713 (F.aux_decl_364 (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => aux_sym_4713 (U ⊓ E.aux_decl_364 (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := aux_sym_5555 u.1
      obtain rfl := h.inj e
      have s := aux_eq_lem_12914 m u.2
      rw [h.aux_sym_1028, h.aux_sym_1028, ← map_neg] at s
      refine ⟨aux_eq_lem_7561.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (aux_sym_5555.trans (LinearMap.map_le_range))), finrank_fin_fun,
    finrank_eq_lem_40 (aux_lem_4423 (aux_lem_32166 m)), Finset.sum_congr rfl fun i _ => finrank_eq_lem_40 (aux_lem_24833 (o i) (aux_lem_4423 (a i))), ← Finset.mul_sum] at this
  rw [AuxStruct54.sd]
  omega
omit h
open AuxNs6218 in
theorem aux_le_lem_5708 {g r : ℕ} {B : AuxNs6218 g} (a : AuxStruct182) (d : auxDef_4049) (y : AuxStruct44) {l : B.L r} {x : B.P r} {𝔲} (s : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h : aux_sym_5787 l x) :
    B.E.aux_sym_5355 (aux_sym_4565 l ⊓ B.E.aux_decl_364 (B.aux_decl_311 x)) (B.aux_decl_311 x) ≤ B.E.aux_sym_5355 (aux_sym_4565 (l ⊓ aux_sym_2974 𝔲 x)) (B.aux_decl_311 x) := by
  have m : aux_sym_5787 (aux_sym_2974 𝔲 x) x := ⟨(aux_lem_23028 a s h.1.1).aux_sym_9307 a.l, aux_lem_4423 (aux_lem_32166 h.2.1)⟩
  obtain ⟨n, e⟩ := aux_sym_8084 a h m
  obtain ⟨g1, g2, -⟩ := aux_eq_lem_16618 a d n
  refine ((y.aux_sym_5791 _ _ _ (aux_lem_24833 (aux_eq_lem_16618 a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := aux_eq_lem_12433 B.e v
  have w := ((B.aux_sym_10405.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := aux_eq_lem_3150 a d h.1.1 w
  have c := (aux_sym_6636 B.aux_sym_10405).aux_decl_364 (y := B.aux_decl_311 x) (aux_sym_8685 (x := x) ▸ aux_mem_lem_2124 h.1.1)
  rw [aux_sym_8685, ← aux_eq_lem_11440 a d s h.1.1] at c
  obtain ⟨u1, aux_sym_8753⟩ := aux_eq_lem_7561.le u.2
  have aux_sym_3055 := aux_iff_lem_2020.1 (aux_eq_lem_7561.le u1).2
  have aux_sym_2416 := aux_iff_lem_2020.1 (aux_sym_2070.2 c aux_sym_8753)
  rw [Pi.sub_comp, aux_sym_8685, aux_sym_6641] at aux_sym_3055 aux_sym_2416
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, aux_sym_3055⟩, u.1, (aux_eq_lem_7561.le u1).1⟩, k _ m.1 ⟨w, aux_sym_2416⟩, u.1, aux_sym_8753⟩)
end AuxNs5875.B
