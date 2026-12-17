import Proofs.Derivation.DerivationPolyPowerSeries5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def aux_sym_133 (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem aux_eq_lem_14862 (I : Fin m → ℕ) (j : Fin m) : (aux_sym_133 I).count j = I j := by
  rw [aux_sym_133, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def aux_sym_9569 (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((aux_sym_133 I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem aux_sym_5286 : aux_sym_9569 D 0 = 1 := by
  rw [aux_sym_9569, show aux_sym_133 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem aux_lem_19528 (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : aux_sym_9569 D (I + Pi.single j 1) = aux_sym_9569 D I * D j := by
  rw [aux_sym_9569, ((List.perm_iff_count (l₂ := aux_sym_133 I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [aux_eq_lem_14862, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [aux_sym_9569]
namespace aux_sym_8188
variable (F : aux_sym_8188 A) {F' : aux_sym_8188 A'} (u : Fin m → A) (l : W →+ A) {δ : aux_sym_10287 A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (aux_sym_9569 D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def AuxStruct245 (δ : aux_sym_10287 A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem aux_sym_8177 : F.aux_sym_6886.AuxStruct245 aux_decl_278 := ⟨aux_lem_11118 _, F.aux_mem_lem_1677⟩
theorem aux_mem_lem_655 (a : A) : (C a, a) ∈ aux_sym_8744 constantCoeff := constantCoeff_C a
theorem aux_sym_1686 {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.aux_sym_8264 (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem aux_lem_70 (w : W) : F.T D 0 l w = l w := (F.aux_eq_lem_238 _).trans (by rw [aux_sym_5286]; rfl)
variable {F u l}
theorem mem_of_subring_lem_10 {Γ : Subring (A × A')} (c : F.aux_sym_995 F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem sum_eq_lem_806 (h : ∀ i j, Commute (D i) (D j)) (r : F.AuxStruct245 δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (aux_sym_9569 D I w) = aux_sym_9569 D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.sum_eq_lem_906 u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (aux_sym_9569 D I w))) = ∑ j, α j • (fun I => l (aux_sym_9569 D I (D j w))) - ∑ c, β c • fun I => l' c (aux_sym_9569 D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, aux_lem_19528 h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def aux_sym_178 (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem aux_lem_14050 (i : Fin m) : (aux_sym_178 u i, (0 : Fin m → A) i) ∈ aux_sym_8744 constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem aux_sym_1584 (i : Fin m) : (aux_sym_178 u i, u i) ∈ F.ev := by simpa [aux_sym_178] using mul_mem (F.aux_lem_6943 (u i)) F.aux_lem_23598
theorem aux_eq_lem_9036 (i : Fin m) : aux_decl_278 (aux_sym_178 u i) = C (u i) := by rw [aux_sym_178, aux_decl_278.leibniz, aux_lem_11118, power_series_eq_lem_14]; simp
variable (F u l) in
theorem aux_sym_2838 (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    aux_decl_278 (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.aux_sym_6886.T D (aux_sym_178 u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (mem_of_subring_lem_10 F.aux_sym_2967 aux_lem_14050 (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => aux_mem_lem_655 _) w) (F.aux_lem_70 l w), mem_of_subring_lem_10 F.aux_sym_7200 aux_sym_1584 (fun _ => F.aux_lem_6943 _) w,
    (sum_eq_lem_806 h F.aux_sym_8177 (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (aux_lem_11118 _).trans (by simp)) w).trans (by
      simp only [aux_eq_lem_9036, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end aux_sym_8188

structure aux_sym_10149 (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → aux_sym_10287 R
  B : Fin m → Matrix n n R
  aux_sym_1126 : ∀ i j f, d i (d j f) = d j (d i f)
  aux_sym_7285 : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace aux_sym_10149
open aux_sym_8188
variable (a : aux_sym_10149 R n m) (F : aux_sym_8188 A) {F' : aux_sym_8188 A'} (x : R →+* A) (u : Fin m → A) {δ : aux_sym_10287 A}
def aux_decl_190 (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem aux_eq_lem_5248 (i : Fin m) (f : R) : a.aux_decl_190 i f = a.d i f := rfl
def aux_sym_5 (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem aux_eq_lem_3748 (i : Fin m) (v : n → R) : a.aux_sym_5 i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem aux_decl_456 (i j : Fin m) : Commute (a.aux_decl_190 i) (a.aux_decl_190 j) := AddMonoidHom.ext (a.aux_sym_1126 i j)
theorem aux_eq_lem_12750 {k : Type} (δ : aux_sym_10287 A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem AuxNs399 (i j : Fin m) : Commute (a.aux_sym_5 i) (a.aux_sym_5 j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (aux_eq_lem_12750 (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.aux_sym_7285 i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.aux_sym_1126 i j] at this ⊢
  linear_combination this
theorem aux_eq_lem_9809 [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.aux_decl_190 u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.aux_sym_2838 u l h
  obtain ⟨K, hK⟩ := F.aux_sym_2838 u x a.aux_decl_456
  refine F.aux_sym_1686 (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.aux_sym_256 (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.aux_decl_190 j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, aux_decl_278.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, aux_eq_lem_5248]; ring
theorem aux_lem_22749 {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.aux_decl_190 u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.aux_sym_2838 u x a.aux_decl_456
  have k : ∀ (f : R) (c : A), aux_decl_278 (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.aux_sym_256 (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, aux_decl_278.leibniz, aux_lem_11118, aux_lem_11118, power_series_eq_lem_14]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.aux_sym_1686 (hK f).2.1 (add_mem (F.aux_lem_6943 _) (mul_mem (F.aux_lem_6943 _) F.aux_lem_23598)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def aux_decl_309 : R →+* A where
  __ := F.T a.aux_decl_190 u x
  map_one' := (a.aux_lem_22749 F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.aux_eq_lem_9809 F x u a.aux_decl_456 (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.aux_sym_5 u (la x b) (Pi.single c 1)
theorem aux_eq_lem_2680 {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.aux_decl_309 F x u (t j) = x (t j) + F.π * u j := (a.aux_lem_22749 F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem aux_eq_lem_4797 : a.aux_decl_309 F x 0 = x := RingHom.ext (F.aux_lem_70 _)
theorem aux_sym_6181 : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.aux_lem_70 _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem aux_eq_lem_9776 (v : n → R) (b : n) : F.T a.aux_sym_5 u (la x b) v = (a.aux_decl_309 F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.aux_eq_lem_9809 F x u a.AuxNs399 (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [aux_eq_lem_3748, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem mem_of_ring_hom_subring_lem_4 {Γ : Subring (A × A')} (c : F.aux_sym_995 F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.aux_decl_309 F x u f, a.aux_decl_309 F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨mem_of_subring_lem_10 c hu hx, fun _ _ => mem_of_subring_lem_10 c hu (fun _ => hx _) _⟩
theorem of_ring_hom_lem_90 (f : A →+* A') (c : F.aux_sym_995 F' (aux_sym_8744 f)) :
    f.comp (a.aux_decl_309 F x u) = a.aux_decl_309 F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.mem_of_ring_hom_subring_lem_4 c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem sum_eq_lem_588 (r : F.AuxStruct245 δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.aux_decl_309 F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.aux_decl_309 F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.aux_decl_309 F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (sum_eq_lem_806 a.aux_decl_456 r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (sum_eq_lem_806 a.AuxNs399 r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, aux_eq_lem_3748, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, aux_eq_lem_9776, show a.aux_sym_5 j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [aux_eq_lem_3748, e]]; rfl
theorem mem_of_matrix_subring_lem {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : aux_sym_10149 R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.aux_decl_309 F y u₀ = x.comp η) (aux_sym_6589 : ∀ k, a.aux_decl_309 F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.aux_decl_309 F y (u₀ + v) = (a.aux_decl_309 F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.aux_decl_309 F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.aux_sym_7793 (m := m)
  have aux_sym_6612 : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.aux_sym_6886.AuxNs78 (power_series_ideal_lem r1) (aux_sym_178 u) (fun I => C (x (aux_sym_9569 a.aux_decl_190 I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have aux_sym_6769 : F.aux_sym_995 F.aux_sym_6886 (aux_sym_8744 C) := of_ring_hom_lem_167 _ (fun k z n => by
    rw [aux_sym_6886, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have aux_sym_1489 : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ aux_sym_8744 constantCoeff := fun k => by
    have := F.aux_sym_2967.AuxNs78 (power_series_ideal_lem r1) r1 (fun _ => aux_mem_lem_655 _) (aux_lem_14050 (u := u)) fun I => aux_mem_lem_655 (x (aux_sym_9569 a.aux_decl_190 I (t k)))
    rw [hV, aux_eq_lem_10837, aux_sym_6612, zero_mul] at this
    simpa using add_mem (aux_mem_lem_655 (u₀ k)) this
  have aux_sym_9435 : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.aux_lem_6943 _) (show (_, _) ∈ _ by
    convert F.aux_sym_7200.AuxNs78 (power_series_ideal_lem r1) r1 (fun _ => F.aux_lem_6943 _) (aux_sym_1584 (u := u)) fun I => F.aux_lem_6943 (x (aux_sym_9569 a.aux_decl_190 I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((aux_sym_6589 k).symm.trans
        ((F.aux_eq_lem_14029 r1 u _ r2).trans ?_))))))
      rw [aux_sym_5286]; rfl)
  obtain ⟨a1, a2⟩ := a.sum_eq_lem_588 (u := aux_sym_178 u) (x := C.comp x) F.aux_sym_8177 (α := 0) fun f => (aux_lem_11118 _).trans (by simp)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b.sum_eq_lem_588 (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.aux_sym_8177 (α := 0) fun f => (aux_lem_11118 _).trans (by simp)
  obtain ⟨a3, aux_sym_6438⟩ := a.mem_of_ring_hom_subring_lem_4 F.aux_sym_2967 (x := C.comp x) (x' := x) (aux_lem_14050 (u := u)) fun _ => aux_mem_lem_655 _
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := b.mem_of_ring_hom_subring_lem_4 F.aux_sym_2967 (x := C.comp y) (x' := y) aux_sym_1489 fun _ => aux_mem_lem_655 _
  obtain ⟨aux_sym_6135, aux_sym_1912⟩ := a.mem_of_ring_hom_subring_lem_4 F.aux_sym_7200 (x := C.comp x) (x' := x) (aux_sym_1584 (u := u)) fun _ => F.aux_lem_6943 _
  obtain ⟨aux_sym_7089, aux_sym_4226⟩ := b.mem_of_ring_hom_subring_lem_4 F.aux_sym_7200 (x := C.comp y) (x' := y) aux_sym_9435 fun _ => F.aux_lem_6943 _
  have aux_sym_5670 : ∀ k, aux_decl_278 (a.aux_decl_309 F.aux_sym_6886 (C.comp x) (aux_sym_178 u) (t k)) = F.aux_sym_6886.π * aux_decl_278 (C (u₀ k) + V k) := fun k => by
    rw [show a.aux_decl_309 F.aux_sym_6886 (C.comp x) (aux_sym_178 u) (t k) = C _ + C F.π * V k from hV k ▸ F.aux_sym_6886.aux_eq_lem_14029 (power_series_ideal_lem r1) _ _ fun I => by
      rw [show F.aux_sym_6886.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => aux_sym_6769.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, aux_decl_278.leibniz, aux_lem_11118, aux_lem_11118, aux_lem_11118, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [aux_eq_lem_4797] at a3
  rw [aux_sym_6181] at aux_sym_6438
  rw [e] at aux_sym_5404
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← aux_sym_5670] at a1 a2 aux_sym_8407 aux_sym_6691
  generalize a.aux_decl_309 F.aux_sym_6886 (C.comp x) (aux_sym_178 u) = τ at *
  generalize b.aux_decl_309 F.aux_sym_6886 (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.aux_sym_256 (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((aux_sym_5404 f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (aux_decl_278 (τ (t k))) (s (b.d k f))
      simp only [map_sub, aux_sym_8407, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.aux_sym_1686 (aux_sym_7089 f) (aux_sym_6135 (η f)) (sub_self _), ?_⟩
  generalize a.Y F.aux_sym_6886 (C.comp x) (aux_sym_178 u) = P at *
  generalize b.Y F.aux_sym_6886 (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map aux_decl_278 = 0 := fun M => Matrix.ext fun _ _ => aux_lem_11118 _
  have g : (Γ.map τ).map aux_decl_278 + Γ.map τ * ∑ j, (F.aux_sym_6886.π * aux_decl_278 (aux_sym_178 u j)) • (a.B j).map τ =
      (∑ k, aux_decl_278 (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map aux_decl_278 = ∑ j, (F.aux_sym_6886.π * aux_decl_278 (aux_sym_178 u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map aux_decl_278 =
      (∑ k, aux_decl_278 (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (aux_decl_278 (A := A))), aux_eq_lem_12750, aux_eq_lem_12750, aux_eq_lem_12750, c0, c0, a2, aux_sym_6691, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.aux_sym_1686 (mem_of_matrix_subring_lem aux_sym_4226 (N := M.map C) (fun _ _ => F.aux_lem_6943 _) i j) (mem_of_matrix_subring_lem (M := Γ.map τ)
    (fun _ _ => aux_sym_6135 _) (mem_of_matrix_subring_lem aux_sym_1912 (N := N.map C) fun _ _ => F.aux_lem_6943 _) i j)
      (F.aux_sym_256 (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (mem_of_matrix_subring_lem aux_sym_9087 (N := M.map C) (N' := M) (fun _ _ => aux_mem_lem_655 _) i j) (mem_of_matrix_subring_lem (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (mem_of_matrix_subring_lem aux_sym_6438 (N := N.map C) (N' := N) fun _ _ => aux_mem_lem_655 _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem aux_sym_7843 {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.aux_decl_309 F x (u + v) = a.aux_decl_309 F (a.aux_decl_309 F x u) v ∧ a.Y F x (u + v) = a.Y F (a.aux_decl_309 F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.aux_eq_lem_2680 F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem aux_sym_121 (b : aux_sym_10149 R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (aux_sym_6589 : ∀ k, a.aux_decl_309 F x u (t k) = x (t k) + F.π * v k) : b.aux_decl_309 F (x.comp η) v = (a.aux_decl_309 F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.aux_decl_309 F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.aux_eq_lem_4797 F _) aux_sym_6589 (M := Γ.map x) (N := 1) (by simp [aux_sym_6181])
end aux_sym_10149

end aux_sym_6671.aux_sym_6522
