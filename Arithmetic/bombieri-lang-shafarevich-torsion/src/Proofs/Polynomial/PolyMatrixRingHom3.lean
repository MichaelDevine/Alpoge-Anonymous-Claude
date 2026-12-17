module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs3478
open Matrix Complex

variable {g M : ℕ}

def auxDef_1247 (a : AuxNs345 g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zmod_eq_lem_100 (hM : 0 < M) (a : AuxNs345 g M) (j : Fin g ⊕ Fin g) :
    ((auxDef_1247 a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [auxDef_1247]

theorem aux_lem_25330 (hM : 0 < M) (a : AuxNs345 g M) :
    (fun j => ((auxDef_1247 a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (zmod_eq_lem_100 hM a)

theorem zmod_lem_50 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ auxDef_1247 (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [zmod_eq_lem_100 hM]
  simp

theorem aux_lem_25984 (hM : 0 < M) (a b : AuxNs345 g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ auxDef_1247 (a + b) j - (auxDef_1247 a j + auxDef_1247 b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [zmod_eq_lem_100 hM]

theorem aux_lem_8407 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    aux_sym_5201 τ (q + q') = aux_sym_5201 τ q + aux_sym_5201 τ q' := by
  unfold aux_sym_5201
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem aux_eq_lem_2541 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    aux_sym_5201 τ (q - q') = aux_sym_5201 τ q - aux_sym_5201 τ q' := by
  unfold aux_sym_5201
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem aux_eq_lem_9252 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    aux_sym_5201 τ (-q) = -aux_sym_5201 τ q := by
  unfold aux_sym_5201
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem of_matrix_complex_lem_37 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    AuxNs5872 τ M (aux_sym_5201 τ (fun j => (a j : ℚ) / M) - aux_sym_5201 τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← aux_eq_lem_2541]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem aux_eq_lem_2752 (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    auxDef_13703 hM n = auxDef_13703 hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [auxDef_13703, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem aux_eq_lem_10429 (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    auxDef_13703 hM n = aux_sym_5276 hM := by
  rw [aux_eq_lem_2752 hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [auxDef_13703, aux_sym_5276, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem aux_eq_lem_11888 (a b : Fin g ⊕ Fin g → ℚ) : aux_sym_71 a b = -aux_sym_71 b a := by
  simp only [aux_sym_71, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem aux_lem_30717 (a b : Fin g ⊕ Fin g → ℤ) :
    aux_sym_71 (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -aux_sym_71 (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [aux_sym_71, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem aux_eq_lem_15382 (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, aux_sym_71 v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [aux_sym_71] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [aux_sym_71] at hk
    push_cast
    linarith

theorem alg_hom_complex_eq_lem_16 [Algebra aux_sym_7787 ℂ] (q : ℚ) :
    ∃ ζ : aux_sym_7787, algebraMap aux_sym_7787 ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : aux_sym_7787) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den aux_sym_7787)
    (Polynomial.degree_cyclotomic_pos q.den aux_sym_7787 q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap aux_sym_7787 ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def auxDef_170 (g M : ℕ) : AddSubgroup (AuxNs345 g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem zmod_iff_lem_23 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ auxDef_170 g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra aux_sym_7787 ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra aux_sym_7787 E]
  {x : aux_sym_10374 g M → E}

def aux_sym_177 (hM : 0 < M) (x : aux_sym_10374 g M → E) (a : AuxNs345 g M) : E :=
  x (auxDef_13703 hM (auxDef_1247 a))

theorem aux_lem_10141 (hM : 0 < M) (hx : x (aux_sym_5276 hM) = 1) {z : Fin g → ℂ}
    (hθ : aux_sym_3667 M τ z ≠ 0) {ev : E →ₐ[aux_sym_7787] ℂ} (h : AuxNs1041 τ x z ev) :
    aux_sym_3667 M τ z (aux_sym_5276 hM) ≠ 0 ∧
      ∀ c, aux_sym_3667 M τ z c = aux_sym_3667 M τ z (aux_sym_5276 hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, aux_sym_3667 M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : aux_sym_3667 M τ z (aux_sym_5276 hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem eq_of_alg_hom_complex_lem_19 {z₀ : Fin g → ℂ} {h_step_6852 : E →ₐ[aux_sym_7787] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ aux_sym_6025, AuxNs1041 τ x z aux_sym_6025 → aux_sym_6025 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w))
    {s s' : E ≃ₐ[aux_sym_7787] E} {p p' : Fin g → ℂ}
    (hs : AuxNs1041 τ x (z₀ + p) (h_step_6852.comp (s : E →ₐ[aux_sym_7787] E)))
    (hs' : AuxNs1041 τ x (z₀ + p') (h_step_6852.comp (s' : E →ₐ[aux_sym_7787] E))) (hp : AuxNs5872 τ M (p - p')) : s = s' := by
  have h1 : AuxNs1041 τ x (z₀ + p') (h_step_6852.comp (s : E →ₐ[aux_sym_7787] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[aux_sym_7787] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (h_step_6852.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[aux_sym_7787] E)

def auxDef_8762 (a : AuxNs345 g M) : E ≃ₐ[aux_sym_7787] E := t fun j => (auxDef_1247 a j : ℚ) / M

theorem alg_hom_zmod_of_complex_lem (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
      AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t q : E →ₐ[aux_sym_7787] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[aux_sym_7787] ℂ} (h : AuxNs1041 τ x z ev) :
    AuxNs1041 τ x (z + aux_sym_5201 τ fun j => n j / M)
      (ev.comp (auxDef_8762 t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[aux_sym_7787] E)) := by
  have h1 := ht (fun j => (auxDef_1247 (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact of_matrix_complex_lem_37 hM τ (zmod_lem_50 hM n)

theorem eq_of_alg_hom_complex_lem_15 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
      AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t q : E →ₐ[aux_sym_7787] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ aux_sym_6025, AuxNs1041 τ x z aux_sym_6025 → aux_sym_6025 = ev)
    {z₀ : Fin g → ℂ} {h_step_6852 : E →ₐ[aux_sym_7787] ℂ} (h₀ : AuxNs1041 τ x z₀ h_step_6852) (a b : AuxNs345 g M) (y : E) :
    auxDef_8762 t (a + b) y = auxDef_8762 t a (auxDef_8762 t b y) := by
  set aux_sym_4055 : Fin g ⊕ Fin g → ℚ := fun j => (auxDef_1247 a j : ℚ) / M
  set aux_sym_5581 : Fin g ⊕ Fin g → ℚ := fun j => (auxDef_1247 b j : ℚ) / M
  have key : auxDef_8762 t (a + b) = (auxDef_8762 t b).trans (auxDef_8762 t a) := by
    have h1 := ht aux_sym_5581 _ _ (ht aux_sym_4055 z₀ h_step_6852 h₀)
    have e : h_step_6852.comp ((auxDef_8762 t b).trans (auxDef_8762 t a) : E →ₐ[aux_sym_7787] E) =
        (h_step_6852.comp (t aux_sym_4055 : E →ₐ[aux_sym_7787] E)).comp (t aux_sym_5581 : E →ₐ[aux_sym_7787] E) := by
      ext y
      rfl
    refine eq_of_alg_hom_complex_lem_19 huniq hper (ht (fun j => (auxDef_1247 (a + b) j : ℚ) / M) z₀ h_step_6852 h₀)
      (p' := aux_sym_5201 τ aux_sym_4055 + aux_sym_5201 τ aux_sym_5581) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : aux_sym_4055 + aux_sym_5581 = fun j => ((auxDef_1247 a j + auxDef_1247 b j : ℤ) : ℚ) / M := by
      funext j
      simp only [aux_sym_4055, aux_sym_5581, Pi.add_apply]
      push_cast
      ring
    rw [← aux_lem_8407, e2]
    exact of_matrix_complex_lem_37 hM τ (aux_lem_25984 hM a b)
  rw [key]
  rfl

theorem alg_hom_zmod_eq_lem_4 (hM : 0 < M) (hτ : AuxNs1421 τ) (hx : x (aux_sym_5276 hM) = 1)
    (hθ : ∀ z, aux_sym_3667 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
      AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t q : E →ₐ[aux_sym_7787] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w))
    (hshift : AuxNs6817) {z₀ : Fin g → ℂ} {h_step_6852 : E →ₐ[aux_sym_7787] ℂ} (h₀ : AuxNs1041 τ x z₀ h_step_6852)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : aux_sym_7787), algebraMap aux_sym_7787 ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (auxDef_13703 hM n') * auxDef_8762 t (fun j => (n' j : ZMod (M ^ 2))) (x (auxDef_13703 hM n)) =
        algebraMap aux_sym_7787 E ζ * x (auxDef_13703 hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = aux_sym_71 (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := alg_hom_complex_eq_lem_16 q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := aux_lem_10141 hM hx (hθ z₀) h₀
  have v₂ := aux_lem_10141 hM hx (hθ _) (alg_hom_zmod_of_complex_lem t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply h_step_6852.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (auxDef_13703 hM n), v₁.2 (auxDef_13703 hM n'), v₁.2 (auxDef_13703 hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem aux_ne_zero_lem_1194 (hM : 0 < M) (hx : x (aux_sym_5276 hM) = 1)
    (hθ : ∀ z, aux_sym_3667 M τ z ≠ 0) (h_step_39047 : DenseRange (aux_sym_5201 τ))
    (hcont : ∀ c, Continuous fun z => aux_sym_3667 M τ z c) (hsupp : ∀ c, ∃ z, aux_sym_3667 M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
      AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t q : E →ₐ[aux_sym_7787] E)))
    {z₀ : Fin g → ℂ} {h_step_6852 : E →ₐ[aux_sym_7787] ℂ} (h₀ : AuxNs1041 τ x z₀ h_step_6852) (c : aux_sym_10374 g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | aux_sym_3667 M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := h_step_39047.exists_mem_open hU ⟨z₁ - z₀, by
    show aux_sym_3667 M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := aux_lem_10141 hM hx (hθ _) (ht q z₀ h_step_6852 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem zmod_iff_of_alg_hom_complex_lem (hM : 0 < M) (hτ : AuxNs1421 τ) (hx : x (aux_sym_5276 hM) = 1)
    (hθ : ∀ z, aux_sym_3667 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
      AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t q : E →ₐ[aux_sym_7787] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w))
    (hshift : AuxNs6817) {z₀ : Fin g → ℂ} {h_step_6852 : E →ₐ[aux_sym_7787] ℂ} (h₀ : AuxNs1041 τ x z₀ h_step_6852)
    (aux_sym_8036 : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    auxDef_8762 t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (auxDef_13703 hM n)) = x (auxDef_13703 hM n) ↔
      ∃ k : ℤ, aux_sym_71 (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, aux_sym_8526, hq⟩ := alg_hom_zmod_eq_lem_4 t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [aux_eq_lem_10429 hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    aux_eq_lem_2752 hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at aux_sym_8526
  rw [aux_sym_8526]
  have e1 : algebraMap aux_sym_7787 E ζ * x (auxDef_13703 hM n) = x (auxDef_13703 hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap aux_sym_7787 E ζ - 1) * x (auxDef_13703 hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (aux_sym_8036 _)
      exact (algebraMap aux_sym_7787 E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap aux_sym_7787 ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem exists_of_alg_hom_complex_lem (hM : 0 < M) (hτ : AuxNs1421 τ) (hx : x (aux_sym_5276 hM) = 1)
    (hθ : ∀ z, aux_sym_3667 M τ z ≠ 0) (hinj : Function.Injective (aux_sym_5201 τ)) (h_step_39047 : DenseRange (aux_sym_5201 τ))
    (hcont : ∀ c, Continuous fun z => aux_sym_3667 M τ z c) (hsupp : ∀ c, ∃ z, aux_sym_3667 M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {h_step_6852 : E →ₐ[aux_sym_7787] ℂ} (h₀ : AuxNs1041 τ x z₀ h_step_6852)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ aux_sym_6025, AuxNs1041 τ x z aux_sym_6025 → aux_sym_6025 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev → ∀ w, AuxNs1041 τ x w ev ↔ AuxNs5872 τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[aux_sym_7787] ℂ), AuxNs1041 τ x z ev →
      AuxNs1041 τ x (z + aux_sym_5201 τ q) (ev.comp (t q : E →ₐ[aux_sym_7787] E)))
    (hshift : AuxNs6817) : ∃ Θ : AuxNs3784 E (AuxNs345 g M), aux_decl_827 τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have aux_sym_8036 := aux_ne_zero_lem_1194 t hM hx hθ h_step_39047 hcont hsupp ht h₀
  have hfix := zmod_iff_of_alg_hom_complex_lem t hM hτ hx hθ ht hper hshift h₀ aux_sym_8036
  have h_step_24407 : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, aux_sym_177 hM x (fun j => (n j : ZMod (M ^ 2))) = x (auxDef_13703 hM n) :=
    fun n => congrArg x (aux_eq_lem_2752 hM fun j => h_step_24407.trans (zmod_lem_50 hM n j))
  have aux_sym_2075 : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, aux_sym_71 (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v aux_sym_6589 j
    obtain ⟨k, hk⟩ := aux_eq_lem_15382 _ aux_sym_6589 j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ auxDef_170 g M, ∀ j, (M : ℤ) ∣ auxDef_1247 a j := fun a ha =>
    (zmod_iff_lem_23 hM _).1 (by rw [aux_lem_25330 hM a]; exact ha)
  refine ⟨⟨auxDef_8762 t, auxDef_170 g M, aux_sym_177 hM x, eq_of_alg_hom_complex_lem_15 t hM ht hper huniq h₀, ?_, fun m => aux_sym_8036 _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => alg_hom_zmod_of_complex_lem t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (auxDef_1247 a j : ℚ) / M) z₀ h_step_6852 h₀
    have e : h_step_6852.comp (t (fun j => (auxDef_1247 a j : ℚ) / M) : E →ₐ[aux_sym_7787] E) = h_step_6852 := by
      ext y
      exact congrArg h_step_6852 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ h_step_6852 h₀ _).1 h1
    rw [sub_add_cancel_left, ← aux_eq_lem_9252] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (auxDef_1247 a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : auxDef_1247 a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← zmod_eq_lem_100 hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, aux_sym_8526, -⟩ :=
      alg_hom_zmod_eq_lem_4 t hM hτ hx hθ ht hper hshift h₀ (auxDef_1247 m) (auxDef_1247 m')
    rw [aux_lem_25330 hM m'] at aux_sym_8526
    have aux_sym_4691 : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (auxDef_13703 hM (auxDef_1247 (m + m'))) =
      ζ⁻¹ • (x (auxDef_13703 hM (auxDef_1247 m')) * auxDef_8762 t m' (x (auxDef_13703 hM (auxDef_1247 m))))
    rw [aux_sym_8526, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ aux_sym_4691, map_one, one_mul]
    exact congrArg x (aux_eq_lem_2752 hM fun j => h_step_24407.trans (aux_lem_25984 hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap aux_sym_7787 E 1 = x (auxDef_13703 hM (auxDef_1247 l))
    rw [aux_eq_lem_10429 hM (hrep l hl), hx, map_one]
  ·
    intro l hl h_step_19292
    have hl₁ : ∀ j, ∃ c, auxDef_1247 l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, zmod_eq_lem_100 hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := aux_sym_2075 u fun e => by
      have h1 := h_step_19292 (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [aux_lem_30717] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← aux_lem_25330 hM m]
    refine (zmod_iff_lem_23 hM _).2 (aux_sym_2075 _ fun e => (hfix (auxDef_1247 m) e).1 ?_)
    have h1 := hm _ ((zmod_iff_lem_23 hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (zmod_iff_lem_23 hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (zmod_iff_lem_23 hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show auxDef_8762 t _ (aux_sym_177 hM x _) = aux_sym_177 hM x _ ↔ _
    rw [hr n, hfix n l, aux_eq_lem_11888]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end AuxNs3478

open AuxNs3478 in
public theorem aux_lem_32460 : auxDef_590 := by
  intro h_step_13802 h_step_17875 h_step_22745 h_step_42701 hTS
  unfold AuxNs3478 matrixComplexDef_82 matrixComplexDef_97
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, h_step_39047, hinj, h_step_55675⟩ := h_step_13802 g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := h_step_17875 g M hM τ hE hτ E x hx
  obtain ⟨z, ev, aux_sym_6589, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have h_step_38820 := h_step_22745 g M hM τ hE hτ E x hx
  choose t ht using h_step_42701 g M hM τ hE hτ E x hx
  exact exists_of_alg_hom_complex_lem t hM hτ.1 hx.2.1 hθ hinj h_step_39047 (fun c => (h_step_55675 c).1.continuous) (fun c => (h_step_55675 c).2)
    (aux_sym_6589 ()) (fun z ev h => (h_step_38820 z ev h).1) (fun z ev h => (h_step_38820 z ev h).2.2.1) ht hTS

end aux_sym_5167.aux_sym_6953.Dual
