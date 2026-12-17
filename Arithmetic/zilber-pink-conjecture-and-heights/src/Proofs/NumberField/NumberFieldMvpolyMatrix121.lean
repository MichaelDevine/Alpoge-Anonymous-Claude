import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation91
import Proofs.Matrix.MatrixRingHomComplexEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem of_ring_hom_subring_lem {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem aux_lem_19358 (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem aux_lem_3233 (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := of_ring_hom_subring_lem (.id F) (fun _ m => aux_lem_19358 (l m)) i
def aux_sym_7481 (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem aux_le_lem_1737 (m : h ∈ S) : S ≤ aux_sym_7481 S h m := fun a u => ⟨0, by simpa using u⟩
theorem aux_mem_lem_368 (m : h ∈ S) : h⁻¹ ∈ aux_sym_7481 S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem aux_le_lem_1628 (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : aux_sym_7481 S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem aux_lem_21588 (m : h ∈ S) (n : h ≠ 0) (e : S' = aux_sym_7481 S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, aux_mem_lem_368 m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem aux_lem_30390 (m : h ∈ S) (n : h ≠ 0) (e : S' = aux_sym_7481 S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := aux_lem_21588 m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem ring_hom_eq_lem_9 (m : h ∈ S) (n : h ≠ 0) (e : S' = aux_sym_7481 S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := aux_lem_21588 m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem aux_exists_lem_567 (m : h ∈ S) (i : IsIntegral (aux_sym_7481 S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (aux_le_lem_1737 m)).toAlgebra
  haveI := aux_lem_21588 m n rfl (aux_le_lem_1737 m)
  haveI : IsScalarTower S (aux_sym_7481 S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem aux_eq_lem_10947 {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem eq_of_ring_hom_lem_267 {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra aux_sym_4014 F] {O O' : Subring ℂ}
theorem alg_hom_iff_lem_22 : a ∈ aux_sym_2745 F O ↔ ∃ c : aux_sym_4014, c.1 ∈ O ∧ algebraMap aux_sym_4014 F c = a := Iff.rfl
theorem aux_sym_3826 {c : aux_sym_4014} (m : c.1 ∈ O) : algebraMap aux_sym_4014 F c ∈ aux_sym_2745 F O := ⟨c, m, rfl⟩
theorem aux_le_lem_7153 (l : O ≤ O') : aux_sym_2745 F O ≤ aux_sym_2745 F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem aux_le_lem_7038 (l : ∀ c : aux_sym_4014, c.1 ∈ O → algebraMap aux_sym_4014 F c ∈ S) : aux_sym_2745 F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def aux_sym_273 (σ : ℂ ≃+* ℂ) (c : aux_sym_4014) : aux_sym_4014 := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem aux_lem_7786 : AuxNs1460 3 := ⟨three_pos, dvd_rfl⟩

namespace aux_sym_1752
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : aux_sym_5046 D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : aux_sym_5527 D.n}
instance : CharZero W.F := (algebraMap aux_sym_4014 W.F).charZero_iff (algebraMap aux_sym_4014 W.F).injective |>.1 inferInstance
theorem aux_sym_9184.aux_sym_208 (h : W.aux_sym_9184 y a z) : a ∈ W.L y := h.2.1
theorem aux_lem_15961 (m : y ∈ D.X) (a : W.L y) : W.aux_sym_9184 y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem aux_sym_9184.aux_lem_361 (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem aux_sym_9184.add (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y b z') : W.aux_sym_9184 y (a + b) (z + z') :=
  ⟨h.1, add_mem h.aux_sym_208 h'.aux_sym_208, (map_add _ (⟨a, h.aux_sym_208⟩ : W.L y) ⟨b, h'.aux_sym_208⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem aux_sym_9184.mul (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y b z') : W.aux_sym_9184 y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.aux_sym_208 h'.aux_sym_208, (map_mul _ (⟨a, h.aux_sym_208⟩ : W.L y) ⟨b, h'.aux_sym_208⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem aux_sym_9184.aux_sym_191 (h : W.aux_sym_9184 y a z) : W.aux_sym_9184 y (-a) (-z) := ⟨h.1, neg_mem h.aux_sym_208, (map_neg _ (⟨a, h.aux_sym_208⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem aux_sym_9184.aux_sym_60 (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y b z') : W.aux_sym_9184 y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.aux_sym_191
theorem aux_sym_3901 (m : y ∈ D.X) : W.aux_sym_9184 y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem aux_lem_19101 (m : y ∈ D.X) : W.aux_sym_9184 y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem aux_lem_28543 (m : y ∈ D.X) (n : ℕ) : W.aux_sym_9184 y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem aux_sym_9184.pow (h : W.aux_sym_9184 y a z) (n : ℕ) : W.aux_sym_9184 y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using aux_sym_3901 h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem aux_lem_26996 {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.aux_sym_9184 y (a i) (z i)) :
    W.aux_sym_9184 y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using aux_lem_19101 m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem aux_sym_9184.aux_sym_82 (h : W.aux_sym_9184 y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (aux_lem_15961 h.1 ⟨_, i⟩)).aux_lem_361 (mul_inv_cancel₀ n ▸ aux_sym_3901 h.1)
  simp [e] at this
theorem aux_sym_9184.int (h : W.aux_sym_9184 y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.aux_sym_9184 y s z) (i : a ∈ W.aux_sym_5530 S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.aux_sym_208
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.aux_sym_208⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem aux_sym_3628.aux_sym_208 (h : W.aux_sym_3628 y ε) : y ∈ D.X := (h 1).1
theorem aux_sym_3628.le (h : W.aux_sym_3628 y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).aux_sym_208
theorem aux_sym_9066 (m : y ∈ D.X) (l : S ≤ W.L y) : W.aux_sym_3628 y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem aux_sym_3628.aux_lem_361 (h : W.aux_sym_3628 y ε) (h' : W.aux_sym_3628 y ε') : ε = ε' := RingHom.ext fun a => (h a).aux_lem_361 (h' a)
theorem aux_sym_3628.aux_sym_81 (h : W.aux_sym_3628 y ε) (l : S' ≤ S) : W.aux_sym_3628 y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem aux_sym_3628.aux_decl_213 {ε : ↥(S ⊔ S') →+* ℂ} (h : W.aux_sym_3628 y (ε.comp (inclusion le_sup_left))) (h' : W.aux_sym_3628 y (ε.comp (inclusion le_sup_right))) :
    W.aux_sym_3628 y ε := by
  have k := aux_sym_9066 h.aux_sym_208 (sup_le h.le h'.le)
  rwa [aux_eq_lem_10947 ((k.aux_sym_81 _).aux_lem_361 h) ((k.aux_sym_81 _).aux_lem_361 h')] at k
theorem aux_lem_27897 {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.aux_sym_9184 y a (ε a)) : W.aux_sym_3628 y ε := by
  have k := aux_sym_9066 m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).aux_sym_208))
  rwa [eq_of_ring_hom_lem_267 e fun a u => (k a).aux_lem_361 (h a u)] at k
theorem ring_hom_exists_lem {p : ℕ} (v : aux_sym_360 p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.aux_sym_9184 y s z) : ∃ ε : S →+* v.V, W.aux_sym_3628 y (aux_sym_5049 v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.aux_sym_208
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, aux_sym_9066 u.1 le⟩
def aux_sym_5849 (W : aux_sym_1752 D C s K) (y : aux_sym_3583 D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem aux_iff_lem_1181 (m : y ∈ D.X) : a ∈ W.aux_sym_5849 y O ↔ ∃ z ∈ O, W.aux_sym_9184 y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ aux_lem_15961 m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.aux_sym_208⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem aux_iff_lem_2097 : a ∈ W.aux_sym_5530 S ↔ IsIntegral S a := Iff.rfl
theorem aux_le_lem_7668 : S ≤ W.aux_sym_5530 S := fun _ => aux_lem_19358
theorem aux_le_lem_3048 (l : S ≤ W.aux_sym_5530 S') : W.aux_sym_5530 S ≤ W.aux_sym_5530 S' := fun _ => of_ring_hom_subring_lem (.id _) l
theorem aux_le_lem_8333 (l : S ≤ S') : W.aux_sym_5530 S ≤ W.aux_sym_5530 S' := aux_le_lem_3048 (l.trans aux_le_lem_7668)
theorem mem_of_ring_hom_lem_18 (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.aux_sym_5530 S') (i : a ∈ W.aux_sym_5530 S) : e a ∈ W.aux_sym_5530 S' := of_ring_hom_subring_lem e l i
theorem aux_le_lem_1582 (m : b ∈ W.aux_sym_5530 S') (l : S ≤ aux_sym_7481 _ b m) : W.aux_sym_5530 S ≤ aux_sym_7481 _ b m := fun _ i =>
  let ⟨n, u⟩ := aux_exists_lem_567 m (aux_lem_3233 l i); ⟨n, aux_le_lem_3048 le_rfl u⟩
theorem aux_iff_lem_75 : a ∈ W.AuxNs34 M ↔ ∀ γ ∈ D.aux_sym_5807 M, W.π (aux_sym_3395 γ.1) a = a := by simp [AuxNs34, mem_iInf]
theorem aux_le_lem_1040 (l : M ∣ M') : W.AuxNs34 M ≤ W.AuxNs34 M' := fun _ u => aux_iff_lem_75.2 fun γ m => aux_iff_lem_75.1 u γ (aux_sym_10111 l m)
theorem aux_mem_lem_2270 (h : a ∈ W.AuxNs34 M) : a⁻¹ ∈ W.AuxNs34 M := aux_iff_lem_75.2 fun γ m => by rw [map_inv₀, aux_iff_lem_75.1 h γ m]
theorem aux_le_lem_8342 : aux_sym_2745 W.F O ≤ W.AuxNs34 M := aux_le_lem_7038 fun c _ => aux_iff_lem_75.2 fun _ _ => AlgEquiv.commutes _ c
theorem aux_mem_lem_1974 (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := aux_sym_2745 W.F O) (subset_closure ⟨l, rfl⟩)
theorem aux_sym_3820 (h : aux_sym_2745 W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem le_of_subring_complex_lem_2 {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (aux_le_lem_7153 l) _
theorem aux_sym_2407 (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem aux_sym_7737 (h : a ∈ W.aux_sym_5530 (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.aux_sym_5530 (W.Z O i') := by
  refine aux_le_lem_1582 (aux_le_lem_7668 (aux_mem_lem_1974 i)) (aux_sym_3820 ((le_sup_left.trans aux_le_lem_7668).trans (aux_le_lem_1737 _)) fun l => ⟨1, aux_le_lem_7668 ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (aux_sym_2407 n _).symm ▸ aux_mem_lem_1974 l
theorem aux_iff_lem_624 : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem aux_lem_80 {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (A : W.AuxNs5052 H N)
include A
namespace AuxNs5052
theorem aux_lem_23390 (m : y ∈ D.X) (c : aux_sym_4014) : W.aux_sym_9184 y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem aux_decl_130 (h : W.aux_sym_9184 y a z) (n : z ≠ 0) : W.aux_sym_9184 y a⁻¹ z⁻¹ := by
  have k := aux_lem_15961 h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.aux_sym_208⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.aux_lem_361 (e ▸ aux_lem_19101 h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.aux_lem_361 (aux_sym_3901 h.1)) ▸ k
theorem aux_decl_448 (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y b z') (n : z' ≠ 0) : W.aux_sym_9184 y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.aux_decl_130 h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.aux_sym_9184 y e w ∧ (w = 0 → e = 0)) → W.aux_sym_9184 y a z → W.aux_sym_9184 y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.aux_lem_361 (u.aux_sym_60 u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.aux_sym_9184 y a z → W.aux_sym_9184 y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).aux_lem_361 u'
theorem aux_eq_lem_9181 (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [aux_lem_7875] using (A.pull 1 1 aux_lem_5485 y u.1 a z).1 u
theorem aux_eq_lem_10290 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (aux_lem_5129 h' h) y u.1 a z).2 (aux_lem_12298 β α y ▸ (A.pull _ _ h' _ (aux_mem_lem_1993 h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem aux_eq_lem_254 (h : aux_sym_10430 D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.aux_eq_lem_10290 h (aux_lem_33225 h), aux_eq_lem_14076 h, A.aux_eq_lem_9181]
theorem aux_eq_lem_4701 (h : aux_sym_10430 D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.aux_eq_lem_10290 (aux_lem_33225 h) h, aux_eq_lem_8832 h, A.aux_eq_lem_9181]
theorem aux_iff_lem_818 (m : γ ∈ D.aux_sym_5807 M) (k : y ∈ D.X) : W.aux_sym_9184 y (W.π (aux_sym_3395 γ.1) a) z ↔ W.aux_sym_9184 (aux_sym_6671.aux_sym_47 γ y) a z :=
  aux_eq_lem_2869 γ y ▸ A.pull 1 _ (aux_lem_11085 m) y k a z
theorem aux_lem_15300 (m : γ ∈ D.aux_sym_5807 M) (u : a ∈ W.AuxNs34 M) (h : W.aux_sym_9184 y a z) : W.aux_sym_9184 (aux_sym_6671.aux_sym_47 γ y) a z :=
  (A.aux_iff_lem_818 m h.1).1 ((aux_iff_lem_75.1 u γ m).symm ▸ h)
theorem aux_mem_lem_1327 (h : aux_sym_10430 D D d α) (u : a ∈ W.AuxNs34 M) : W.π α a ∈ W.AuxNs34 (M * d ^ 2) := aux_iff_lem_75.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := aux_eq_lem_3146 h m
  rw [A.aux_eq_lem_10290 (aux_lem_11085 m) h, e, ← A.aux_eq_lem_10290 h (aux_lem_11085 k), aux_iff_lem_75.1 u δ k]
theorem aux_eq_lem_7232 (m : γ ∈ D.aux_sym_5807 3) : W.ζ (aux_sym_3395 γ.1) = W.ζ 1 := by simpa using (A.aux_sym_7843 1 1 1 1 aux_lem_5485 aux_lem_5485).2 γ m
theorem aux_eq_lem_4550 (h : aux_sym_10430 D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.aux_sym_7843 d α 1 1 h aux_lem_5485).1 i l
theorem aux_mem_lem_792 (h : aux_sym_10430 D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.AuxNs34 (3 * d ^ 2) := aux_iff_lem_75.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := aux_eq_lem_3146 h m
  rw [(A.aux_sym_7843 _ _ _ _ (aux_lem_11085 m) h).1, e, (A.aux_sym_7843 _ _ _ _ h h).2 δ k, A.aux_eq_lem_7232 (aux_sym_10111 (dvd_mul_right _ _) m)]
theorem aux_mem_lem_728 (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.AuxNs34 M := aux_le_lem_1040 h (A.aux_mem_lem_792 aux_lem_5485 i l)
theorem aux_le_lem_7838 (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (aux_sym_3820 aux_le_lem_8342 (A.aux_mem_lem_728 h i)) aux_le_lem_7668
theorem aux_sym_10288 (a : 𝓞 K) : ∃ c : aux_sym_4014, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem aux_lem_10138 (m : y ∈ D.X) (a : 𝓞 K) : W.aux_sym_9184 y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.aux_sym_10288 a; e ▸ u ▸ A.aux_lem_23390 m c
theorem mem_of_complex_lem_155 (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ aux_sym_2745 W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.aux_sym_10288 a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem aux_eq_lem_10789 (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.aux_sym_10288 a; u ▸ AlgEquiv.commutes _ c
theorem aux_sym_9409 : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem aux_mem_lem_64 (a : 𝓞 K) : W.κ a ∈ W.S j := (A.aux_sym_9409.1 le_rfl).1.1 a
theorem aux_mem_lem_1739 (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.aux_sym_9409.1 le_rfl).1.2 l
theorem aux_mem_lem_1720 (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := aux_lem_80 A.aux_mem_lem_64 A.aux_mem_lem_1739 _
theorem mem_of_complex_lem_158 (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := aux_lem_80 (fun a => le_sup_left (a := aux_sym_2745 _ _) (A.mem_of_complex_lem_155 V a)) aux_mem_lem_1974 _
theorem aux_le_lem_1309 : W.Z O (W.i j) ≤ W.S j ⊔ aux_sym_2745 W.F O := aux_sym_3820 le_sup_right fun l => le_sup_left (a := W.S j) (A.aux_mem_lem_1739 l)
theorem aux_mem_lem_2622 (h : aux_sym_10430 D D d α) : W.h i j α ∈ W.AuxNs34 (3 * d ^ 2) := aux_lem_80 (fun a => aux_le_lem_8342 (A.mem_of_complex_lem_155 ⊤ a)) (A.aux_mem_lem_792 h i) _
theorem aux_le_lem_10060 (h : 3 ∣ M) : W.S j ≤ W.AuxNs34 M := A.aux_sym_9409.2 ⟨⟨fun a => aux_le_lem_8342 (A.mem_of_complex_lem_155 ⊤ a), A.aux_mem_lem_728 h _⟩, aux_mem_lem_2270 (natCast_mem (W.AuxNs34 M) N),
  aux_mem_lem_2270 (aux_le_lem_1040 (M := 3 * 1 ^ 2) h (A.aux_mem_lem_2622 aux_lem_5485))⟩
theorem aux_eq_lem_9244 (m : γ ∈ D.aux_sym_5807 3) (u : a ∈ W.S j) : W.π (aux_sym_3395 γ.1) a = a := aux_iff_lem_75.1 (A.aux_le_lem_10060 dvd_rfl u) γ m
theorem aux_eq_lem_16425 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem aux_sym_1398 (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.aux_eq_lem_16425 j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem aux_sym_5205 (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem aux_ne_zero_lem_500 (h : aux_sym_10430 D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.aux_eq_lem_4550 h i i
  simp [f, e, n] at this
theorem aux_eq_lem_914 (h : aux_sym_10430 D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.aux_sym_5205 j'
  have n := A.aux_ne_zero_lem_500 h (A.aux_sym_1398 j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.aux_eq_lem_10789]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.aux_eq_lem_4550 h _ l)).trans (by field_simp)).symm)
theorem aux_ne_zero_lem_551 (h : aux_sym_10430 D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.aux_eq_lem_914 h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.aux_ne_zero_lem_500 h (A.aux_sym_1398 j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem aux_le_lem_2897 (h : aux_sym_10430 D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.aux_eq_lem_914 h i j'
  obtain ⟨_, -, q⟩ := A.aux_eq_lem_16425 j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.aux_ne_zero_lem_500 h (A.aux_sym_1398 j')
  have aux_sym_6544 := A.aux_ne_zero_lem_551 (j' := j') h n
  have aux_sym_1186 : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [aux_sym_1752.h, q]
  refine map_le_iff_le_comap.2 (A.aux_sym_9409.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.aux_eq_lem_10789 a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.aux_eq_lem_4550 h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (aux_lem_80 k w P)) u)
    have aux_sym_9071 := right_ne_zero_of_mul (q' ▸ aux_sym_6544)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem aux_eq_lem_11434 : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.aux_eq_lem_9181 b).symm ▸ u, fun u => ⟨_, u, A.aux_eq_lem_9181 _⟩⟩
theorem aux_eq_lem_14319 (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = aux_sym_7481 S _ (l (A.aux_mem_lem_1720 j')) := by
  refine le_antisymm (sup_le (aux_le_lem_1737 _) (A.aux_eq_lem_11434.ge.trans (A.aux_le_lem_2897 aux_lem_5485 (A.aux_sym_1398 j) (fun a => aux_le_lem_1737 _ (l (A.aux_mem_lem_64 a)))
    (aux_le_lem_1737 _ (l (A.aux_sym_9409.1 le_rfl).2.1)) (fun a => aux_le_lem_1737 _ (l (A.aux_mem_lem_1739 a))) (aux_mem_lem_368 _)))) (aux_le_lem_1628 _ (A.aux_ne_zero_lem_551 aux_lem_5485 (A.aux_sym_1398 j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.aux_eq_lem_914 aux_lem_5485 (W.i j) j'
  rw [he, A.aux_eq_lem_9181, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.aux_mem_lem_1739 _) _) (A.aux_sym_9409.1 le_rfl).2.2)
theorem eq_of_complex_lem_124 (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ aux_sym_2745 W.F V.toSubring = aux_sym_7481 _ _ (A.mem_of_complex_lem_158 (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.aux_sym_9409.2 ⟨⟨fun a => aux_le_lem_1737 _ (le_sup_left (a := aux_sym_2745 _ _) (A.mem_of_complex_lem_155 V a)), fun l => aux_le_lem_1737 _ (aux_mem_lem_1974 l)⟩,
    aux_le_lem_1737 _ (le_sup_left (a := aux_sym_2745 _ _) ⟨(N : aux_sym_4014)⁻¹, ?_, by simp⟩), aux_mem_lem_368 _⟩) (le_sup_left.trans (aux_le_lem_1737 _)))
    (aux_le_lem_1628 _ (A.gen j).2.1 A.aux_le_lem_1309 (le_sup_left (a := W.S j) (A.aux_sym_9409.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem aux_ne_zero_lem_1060 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 aux_lem_5485 i (W.i j)).2 y m).2 n).2.aux_sym_82 (div_ne_zero (A.aux_sym_1398 j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.aux_mem_lem_1739 i)
theorem aux_lem_22957 (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.aux_sym_9184 y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 aux_lem_5485 i l).2 y m).2 n).2
theorem aux_le_lem_3901 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F ⊤) ≤ W.L y :=
  (aux_le_lem_1582 (aux_le_lem_7668 (A.mem_of_complex_lem_158 ⊤)) ((A.eq_of_complex_lem_124 ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, aux_le_lem_7668 u⟩)).trans
    (aux_le_lem_1628 _ (A.gen j).2.1 ((A.reg y m _).1 (A.aux_ne_zero_lem_1060 m l)).2 (l (A.aux_sym_9409.1 le_rfl).2.2))
theorem aux_sym_78 {p : ℕ} {v : aux_sym_360 p} {ε : W.S j →+* v.V} (h : W.aux_sym_3628 y (aux_sym_5049 v ε)) : AuxStruct76 v C (W.i j) y := by
  have n := A.aux_ne_zero_lem_1060 h.aux_sym_208 h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.aux_mem_lem_1739 l⟩ := fun l => (A.aux_lem_22957 h.aux_sym_208 n l).aux_lem_361 (h ⟨_, A.aux_mem_lem_1739 l⟩)
  obtain ⟨T, m, q⟩ := A.aux_eq_lem_16425 j
  refine ⟨h.aux_sym_208, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, aux_lem_80 A.aux_mem_lem_64 A.aux_mem_lem_1739 P⟩ * ⟨_, (A.aux_sym_9409.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [aux_sym_1752.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end AuxNs5052
end aux_sym_1752

end aux_sym_6671.aux_sym_2206
