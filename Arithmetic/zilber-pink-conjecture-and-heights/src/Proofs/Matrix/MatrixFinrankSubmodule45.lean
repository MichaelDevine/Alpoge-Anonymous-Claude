import Proofs.Matrix.MatrixLinearMapRingHomIff3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2902
open Matrix Module aux_sym_6671.L
variable {n m : ℕ} {U U' V : aux_sym_5898 n}

def aux_sym_10903 (U : aux_sym_5898 n) : Submodule aux_sym_7833 (aux_sym_3583 n aux_sym_7833) where
  carrier := {y | ∀ φ : aux_sym_7833 →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem aux_sym_8751 : ∃ φ : aux_sym_7833 →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ aux_sym_7833 q) = q :=
  ((Algebra.linearMap ℚ aux_sym_7833).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ aux_sym_7833).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem eq_of_linear_map_lem_12 (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (x : aux_sym_3583 n ℚ) : φ ∘ aux_sym_4055 x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ aux_sym_7833 (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem eq_of_linear_map_lem_49 (φ : aux_sym_7833 →ₗ[ℚ] ℚ) (α : aux_sym_9930 m n ℚ) (y : aux_sym_3583 n aux_sym_7833) : φ ∘ (aux_sym_7848 α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ aux_sym_7833 (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem aux_decl_321 {y z : aux_sym_3583 n aux_sym_7833} (h : ∀ φ : aux_sym_7833 →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem aux_iff_lem_1497 {x : aux_sym_3583 n ℚ} : aux_sym_4055 x ∈ aux_sym_10903 U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := aux_sym_8751; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => eq_of_linear_map_lem_12 φ x ▸ U.smul_mem _ h⟩
theorem aux_le_lem_7405 (h : U ≤ V) : aux_sym_10903 U ≤ aux_sym_10903 V := fun _ a φ => h (a φ)
theorem aux_mem_lem_1206 (y : aux_sym_3583 n aux_sym_7833) : y ∈ aux_sym_10903 ⊤ := fun _ => trivial
theorem aux_eq_zero_lem_2039 {y : aux_sym_3583 n aux_sym_7833} (h : y ∈ aux_sym_10903 ⊥) : y = 0 := aux_decl_321 fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem aux_mem_lem_2256 {y : aux_sym_3583 n aux_sym_7833} (a : y ∈ aux_sym_10903 U) (b : y ∈ aux_sym_10903 V) : y ∈ aux_sym_10903 (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem aux_mem_lem_322 {α : aux_sym_9930 m n ℚ} {W : aux_sym_5898 m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : aux_sym_3583 n aux_sym_7833} (a : y ∈ aux_sym_10903 U) : aux_sym_7848 α *ᵥ y ∈ aux_sym_10903 W :=
  fun φ => eq_of_linear_map_lem_49 φ α y ▸ h _ (a φ)
theorem eq_zero_of_linear_map_lem_2 {α : aux_sym_9930 m n ℚ} {y : aux_sym_3583 n aux_sym_7833} (h : aux_sym_7848 α *ᵥ y = 0) (φ : aux_sym_7833 →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← eq_of_linear_map_lem_49, h]; exact funext fun _ => φ.map_zero
theorem proj (U : aux_sym_5898 n) : ∃ P : aux_sym_5046 n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem le_of_submodule_lem_40 {W : Submodule aux_sym_7833 (aux_sym_3583 n aux_sym_7833)} (h : ∀ x ∈ U, aux_sym_4055 x ∈ W) : aux_sym_10903 U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : aux_sym_7848 P *ᵥ y = y := aux_decl_321 fun φ => (eq_of_linear_map_lem_49 φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← aux_eq_lem_8346, aux_sym_587]
  exact W.smul_mem _ (h _ (p _))
theorem iff_of_submodule_lem {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem aux_sym_3266 {W : aux_sym_5898 n} (h : ∀ a, aux_sym_7755 a ∈ U → aux_sym_7755 a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := aux_lt_lem_566 x x
  exact (iff_of_submodule_lem p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem aux_sym_351 {g : aux_sym_9930 m n aux_sym_7833} {W : Submodule aux_sym_7833 (aux_sym_3583 m aux_sym_7833)} (h : ∀ x ∈ U, g *ᵥ aux_sym_4055 x ∈ W) : ∀ y ∈ aux_sym_10903 U, g *ᵥ y ∈ W :=
  le_of_submodule_lem_40 (W := W.comap g.mulVecLin) h
theorem mul_le' {g : aux_sym_9930 m n aux_sym_7833} {W : Submodule aux_sym_7833 (aux_sym_3583 m aux_sym_7833)} (h : ∀ a, aux_sym_7755 a ∈ U → g *ᵥ aux_sym_4055 (aux_sym_7755 a) ∈ W) :
    ∀ y ∈ aux_sym_10903 U, g *ᵥ y ∈ W := aux_sym_351 (aux_sym_3266 (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap aux_sym_4055) h)
theorem aux_eq_zero_lem_1859 (U : aux_sym_5898 n) : ∃ (d : ℕ) (Q : aux_sym_5046 n ℤ), 0 < d ∧ (∀ x ∈ U, aux_sym_3395 Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - aux_sym_3395 Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := aux_lt_lem_165 (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem aux_mem_lem_2304 {b : ℕ → aux_sym_3583 n ℤ} (h : ∀ N, aux_sym_7755 (b N) ∈ U) : aux_sym_6589 b ∈ aux_sym_10903 U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := aux_eq_zero_lem_1859 U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => aux_injective_lem_79 (by rw [aux_eq_lem_11509, q _ (h N), aux_lem_11929])
  have := r (φ ∘ aux_sym_6589 b)
  rwa [eq_zero_of_linear_map_lem_2 (by rw [← aux_lem_10617, ← aux_lem_12130, e, aux_eq_lem_5740, aux_lem_11929, map_zero]), sub_zero, iff_of_submodule_lem p] at this

variable {u u' : ℕ → aux_sym_5046 n ℤ} {v : ℕ → aux_sym_5046 m ℤ}
theorem aux_iff_lem_713 (c : AuxNs6696 u) : AuxNs339 u U U' ↔ ∀ y ∈ aux_sym_10903 U, aux_sym_41 u *ᵥ y ∈ aux_sym_10903 U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, aux_sym_7755 z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [aux_lem_11929]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← aux_eq_lem_5740, ← aux_lem_12130, aux_eq_lem_1113 e']
    exact aux_mem_lem_2304 e
  · obtain ⟨d, Q, p', q, r⟩ := aux_eq_zero_lem_1859 U'
    have t := Nat.mul_pos p' p
    have := (aux_lem_19343 ((AuxNs6696.const Q).mul c) (a := a)).2 (by
      rw [aux_eq_lem_308, aux_lem_10617, ← mulVec_mulVec]; exact aux_eq_zero_lem_2039 (aux_mem_lem_322 q (h _ (aux_iff_lem_1497.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (iff_of_submodule_lem p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (aux_sym_7755 (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← aux_eq_lem_11509, mulVec_mulVec]
      simp only [aux_sym_7755, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (aux_lem_32960 (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem aux_lem_5489 (c : AuxNs6696 u) (h : ∀ x ∈ U, aux_sym_41 u *ᵥ aux_sym_4055 x ∈ aux_sym_10903 U') : AuxNs339 u U U' := (aux_iff_lem_713 c).2 (aux_sym_351 h)
theorem aux_iff_lem_1864 (c : AuxNs6696 u) {a a' : aux_sym_3583 n ℚ} : aux_sym_6097 u a a' ↔ aux_sym_41 u *ᵥ aux_sym_4055 a = aux_sym_4055 a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [aux_iff_lem_1245 c, e, e', map_smul, map_smul, mulVec_smul, aux_decl_336 p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := aux_lt_lem_566 a a'
    exact ⟨d, A, A', p, e, e', by rwa [aux_iff_lem_1245 c, e, e', map_smul, map_smul, mulVec_smul, aux_decl_336 p]⟩⟩
theorem aux_iff_lem_1443 (c : AuxNs6696 u) (c' : AuxNs6696 v) {A B : aux_sym_9930 m n ℤ} :
    (∀ N, 0 < N → aux_sym_2711 N (v N * A) (B * u N)) ↔ aux_sym_41 v * aux_sym_7848 (aux_sym_3395 A) = aux_sym_7848 (aux_sym_3395 B) * aux_sym_41 u :=
  (aux_iff_lem_1224 (c'.mul (.const A)) ((AuxNs6696.const B).mul c)).trans (by rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, aux_lem_10617])
theorem aux_iff_lem_888 (c : AuxNs6696 u) (c' : AuxNs6696 v) {α β : aux_sym_9930 m n ℚ} : aux_sym_5838 u v α β ↔ aux_sym_41 v * aux_sym_7848 α = aux_sym_7848 β * aux_sym_41 u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [aux_iff_lem_1443 c c', aux_sym_3395, aux_sym_3395, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, aux_decl_336 p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := aux_lt_lem_165 α β
    exact ⟨d, A, B, p, e, e', by rwa [aux_iff_lem_1443 c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, aux_decl_336 p]⟩⟩
theorem aux_iff_lem_1450 (c : AuxNs6696 u) (c' : AuxNs6696 v) {α β : aux_sym_9930 m n ℚ} :
    matrixDef_261 u v U α β ↔ ∀ y ∈ aux_sym_10903 U, aux_sym_41 v *ᵥ aux_sym_7848 α *ᵥ y = aux_sym_7848 β *ᵥ aux_sym_41 u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : aux_sym_9930 m n ℤ), 0 < d → aux_sym_3395 A = (d : ℚ) • α → aux_sym_3395 B = (d : ℚ) • β → ∀ y,
      aux_sym_41 (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ aux_sym_41 v *ᵥ aux_sym_7848 α *ᵥ y = aux_sym_7848 β *ᵥ aux_sym_41 u *ᵥ y := fun d A B p e e' y => by
    rw [aux_eq_lem_4200, aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617, aux_lem_10617, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, aux_decl_336 p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : aux_sym_9930 m n ℤ => (c'.mul (.const A)).aux_sym_60 ((AuxNs6696.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (aux_lem_19343 (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := aux_lt_lem_165 α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (aux_lem_19343 (w A B)).2 ((k d A B p e e' _).2 (h _ (aux_iff_lem_1497.2 b))) N q⟩

theorem mem_of_submodule_lem_106 {w w' : aux_sym_5046 n aux_sym_7833} (e : w * w' = 1) {W : Submodule aux_sym_7833 (aux_sym_3583 n aux_sym_7833)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : aux_sym_3583 n aux_sym_7833}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem aux_decl_16 {g g' : aux_sym_5046 n aux_sym_7833} (e : g * g' = 1) (h : ∀ y ∈ aux_sym_10903 U, g *ᵥ y ∈ aux_sym_10903 U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ aux_sym_10903 U', g' *ᵥ y ∈ aux_sym_10903 U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, aux_sym_7848 (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ aux_sym_10903 U → g' *ᵥ y ∈ aux_sym_10903 U := fun y c =>
    mem_of_submodule_lem_106 (w := aux_sym_7848 (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * aux_sym_7848 (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← aux_eq_lem_11842, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, aux_eq_lem_885])
      (fun z d => by rw [← mulVec_mulVec]; exact aux_mem_lem_322 b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (aux_mem_lem_322 b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (aux_sym_4055 (T.symm x)) (by rw [aux_sym_587, a, aux_iff_lem_1497]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, aux_iff_lem_1497] at this
theorem aux_lem_550 {g g' : aux_sym_5046 n aux_sym_7833} (e : g * g' = 1) (h : ∀ y ∈ aux_sym_10903 U, g *ᵥ y ∈ aux_sym_10903 U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (aux_decl_16 e h r).2

theorem eq_of_ring_hom_lem_405 {R S : Type} [CommRing R] [CommRing S] (L : MatrixSumStruct n) (φ : R →+* S) (x : aux_sym_3583 n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_7134 (L : MatrixSumStruct n) (x : aux_sym_3583 n ℚ) : ad L aux_sym_7833 (aux_sym_4055 x) = aux_sym_7848 (ad L ℚ x) := (eq_of_ring_hom_lem_405 L (algebraMap ℚ aux_sym_7833) x).symm
theorem aux_eq_lem_14438 (L : MatrixSumStruct n) (x : ℕ → aux_sym_3583 n ℤ) : aux_sym_41 (fun N => ad L ℤ (x N)) = ad L aux_sym_7833 (aux_sym_6589 x) := by
  rw [aux_sym_6589, ← eq_of_ring_hom_lem_405, aux_sym_41]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem aux_eq_lem_9349 (L : MatrixSumStruct n) : aux_sym_9261 L aux_sym_7833 = aux_sym_7848 (aux_sym_9261 L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ aux_sym_7833) _).symm
theorem aux_lem_1673 {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {g : aux_sym_9930 m n aux_sym_7833}
    (h : ∀ a, g * ad L aux_sym_7833 (aux_sym_4055 (aux_sym_7755 a)) = ad L' aux_sym_7833 (g *ᵥ aux_sym_4055 (aux_sym_7755 a)) * g) (x : aux_sym_3583 n aux_sym_7833) : g * ad L aux_sym_7833 x = ad L' aux_sym_7833 (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [aux_eq_lem_8346, aux_eq_lem_15803] at e
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace aux_sym_7879
variable {D : AuxStruct54} {u u' : ℕ → aux_sym_5046 D.n ℤ} (w : aux_sym_7879 D u u')
include w
theorem symm : aux_sym_7879 D u' u := ⟨fun N N' p d => (w.aux_sym_6375 N N' p d).symm, fun N p a => (w.aux_sym_1028 N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : AuxNs6696 u := fun N N' p d => (w.aux_sym_6375 N N' p d).1
theorem i : aux_sym_41 u * aux_sym_41 u' = 1 := by rw [← aux_eq_lem_308, ← aux_lem_25729]; exact aux_sym_3133 fun N p => (w.inv N p).2
theorem aux_sym_1850 (y : aux_sym_3583 D.n aux_sym_7833) : aux_sym_41 u *ᵥ aux_sym_41 u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : aux_sym_10576 D.L (aux_sym_41 u) := aux_lem_1673 fun a => by
  rw [← aux_eq_lem_5740, ← aux_lem_12130, ← aux_eq_lem_14438, ← aux_eq_lem_14438, ← aux_eq_lem_308, ← aux_eq_lem_308]; exact aux_sym_3133 fun N p => (w.aux_sym_1028 N p a).1
theorem k (y z : aux_sym_3583 D.n aux_sym_7833) : aux_decl_12 D (aux_sym_41 u *ᵥ y) (aux_sym_41 u *ᵥ z) = aux_decl_12 D y z := by
  rw [aux_decl_12, aux_decl_12, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.aux_sym_9261 w.i]
end aux_sym_7879

end aux_sym_6671.aux_sym_2902
