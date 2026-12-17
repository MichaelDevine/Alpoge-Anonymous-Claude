import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961

open aux_sym_4702 (aux_sym_6157 aux_sym_4014 aux_sym_10576)

section h_step_6108
variable {T : aux_sym_6157}

theorem complex_iff_lem_40 {j : ℕ} {f : T.R} : T.aux_sym_235 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem aux_lem_13168 (j : ℕ) : T.aux_sym_235 j 0 := complex_iff_lem_40.2 fun s x => by simp

theorem aux_lem_5287 : T.aux_sym_235 0 1 := complex_iff_lem_40.2 fun s x => by simp

theorem alg_hom_lem_59 (q : aux_sym_4014) : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R q) := complex_iff_lem_40.2 fun s x => by simp

theorem aux_lem_10646 {i j : ℕ} {f g : T.R} (hf : T.aux_sym_235 i f) (hg : T.aux_sym_235 j g) : T.aux_sym_235 (i + j) (f * g) :=
  complex_iff_lem_40.2 fun s x => by rw [map_mul, map_mul, complex_iff_lem_40.1 hf s x, complex_iff_lem_40.1 hg s x, pow_add]; ring

theorem aux_lem_27672 {j : ℕ} {f g : T.R} (hf : T.aux_sym_235 j f) (hg : T.aux_sym_235 j g) : T.aux_sym_235 j (f + g) :=
  complex_iff_lem_40.2 fun s x => by rw [map_add, map_add, complex_iff_lem_40.1 hf s x, complex_iff_lem_40.1 hg s x]; ring

theorem aux_lem_29372 {j : ℕ} {f : T.R} (hf : T.aux_sym_235 j f) : T.aux_sym_235 j (-f) :=
  complex_iff_lem_40.2 fun s x => by rw [map_neg, map_neg, complex_iff_lem_40.1 hf s x]; ring

theorem aux_lem_25915 {j : ℕ} {f : T.R} (hf : T.aux_sym_235 j f) (n : ℕ) : T.aux_sym_235 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (aux_lem_5287 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact aux_lem_10646 ih hf

theorem aux_eq_zero_lem_740 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn aux_sym_4014 id ({f} : Set T.R) := (linearIndepOn_singleton_iff aux_sym_4014).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem finset_eq_zero_of_complex_sum_lem_2 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem finset_eq_zero_of_sum_lem_3 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.aux_sym_235 j f) (hg : ∀ i, T.aux_sym_235 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply finset_eq_zero_of_complex_sum_lem_2 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := complex_iff_lem_40.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [complex_iff_lem_40.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => aux_eq_zero_lem_740 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply aux_eq_zero_lem_740; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply aux_eq_zero_lem_740; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem aux_lem_28023 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.aux_sym_235 j g) (h_step_30175 : T.aux_sym_235 (l + j) (a * g)) : T.aux_sym_235 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.aux_sym_8744 a
  have aux_sym_6647 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi aux_sym_5033
    have hm : c i * g = 0 := by
      apply aux_eq_zero_lem_740; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (finset_eq_zero_of_complex_sum_lem_2 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg aux_sym_5033, zero_mul]
        · intro s hs
          have e1 := complex_iff_lem_40.1 h_step_30175 (Units.mk0 s hs) x
          have e2 := complex_iff_lem_40.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have aux_sym_7858 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [complex_iff_lem_40.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := aux_sym_7858
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi aux_sym_5033 => aux_sym_6647 i hi aux_sym_5033)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => aux_sym_6647 i hi (fun h => hl (h ▸ hi)))]
    exact aux_lem_13168 l

theorem mem_of_subgroup_lem_5 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aux_sym_35 A) (hg : g ∈ T.aux_sym_35 A) : f * g ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem mem_of_subgroup_lem_26 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aux_sym_35 A) (hg : g ∈ T.aux_sym_35 A) : f + g ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem mem_of_subgroup_lem_4 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aux_sym_35 A) : -f ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem mem_of_subgroup_lem_18 {A : Subgroup T.G} : (1 : T.R) ∈ T.aux_sym_35 A := fun γ _ => map_one _
theorem mem_of_subgroup_lem_7 {A : Subgroup T.G} : (0 : T.R) ∈ T.aux_sym_35 A := fun γ _ => map_zero _
theorem mem_of_subgroup_lem_10 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aux_sym_35 A) (n : ℕ) : f ^ n ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem aux_mem_lem_821 (f : T.R) : f ∈ T.aux_sym_35 ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem eq_of_complex_lem_106 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem of_complex_lem_834 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_step_36738, h_step_13757, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, mem_of_subgroup_lem_26 (mem_of_subgroup_lem_5 hf hg') (mem_of_subgroup_lem_5 hf' hg), g * g', mem_of_subgroup_lem_5 hg hg',
    aux_lem_27672 (aux_lem_10646 aux_sym_7270 h_step_13757) (by rw [add_comm]; exact aux_lem_10646 h_step_36738 aux_sym_4448), aux_lem_10646 aux_sym_4448 h_step_13757,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem of_complex_lem_264 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_step_36738, h_step_13757, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', mem_of_subgroup_lem_5 hf hf', g * g', mem_of_subgroup_lem_5 hg hg', aux_lem_10646 aux_sym_7270 h_step_36738, aux_lem_10646 aux_sym_4448 h_step_13757,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem of_complex_lem_406 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  refine ⟨j, -f, mem_of_subgroup_lem_4 hf, g, hg, aux_lem_29372 aux_sym_7270, aux_sym_4448, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem aux_lem_23419 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, mem_of_subgroup_lem_7, 1, mem_of_subgroup_lem_18, aux_lem_13168 0, aux_lem_5287, by simp, by simp, by simp⟩

theorem aux_lem_12290 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, mem_of_subgroup_lem_18, 1, mem_of_subgroup_lem_18, aux_lem_5287, aux_lem_5287, by simp, by simp, by simp⟩

theorem aux_sym_9557 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have aux_sym_706 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply aux_sym_706; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, aux_sym_4448, aux_sym_7270, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_step_6108

def subringSubgroupDef_3 (T : aux_sym_6157) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, of_complex_lem_264 h h'⟩
  one_mem' := ⟨1, aux_lem_12290⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, of_complex_lem_834 h h'⟩
  zero_mem' := ⟨0, aux_lem_23419⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, of_complex_lem_406 h⟩

theorem iff_of_subgroup_lem_4 {T : aux_sym_6157} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ subringSubgroupDef_3 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def ringHomSubgroupComplexDef_4 (T : aux_sym_6157) (A : Subgroup T.G) (x : T.X) : subringSubgroupDef_3 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := eq_of_complex_lem_106 (Classical.choose_spec (subringSubgroupDef_3 T A x).one_mem) aux_lem_12290
  map_mul' a b := eq_of_complex_lem_106 (Classical.choose_spec (a * b).2) (of_complex_lem_264 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := eq_of_complex_lem_106 (Classical.choose_spec (subringSubgroupDef_3 T A x).zero_mem) aux_lem_23419
  map_add' a b := eq_of_complex_lem_106 (Classical.choose_spec (a + b).2) (of_complex_lem_834 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem aux_sym_800 {T : aux_sym_6157} {A : Subgroup T.G} {x : T.X} (a : subringSubgroupDef_3 T A x) : Val A x a.1 (ringHomSubgroupComplexDef_4 T A x a) :=
  Classical.choose_spec a.2

theorem ring_hom_subring_iff_of_subgroup_lem (T : aux_sym_6157) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨subringSubgroupDef_3 T A x, ringHomSubgroupComplexDef_4 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, eq_of_complex_lem_106 (aux_sym_800 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact aux_sym_800 ⟨a, ha⟩
  · intro a ha; exact ⟨_, aux_sym_9557 (aux_sym_800 a) ha⟩

def ringHomDef_159 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem eq_of_ring_hom_lem_421 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomDef_159 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def ringHomDef_112 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := ringHomDef_159 T Ψ h
  map_one' := T.φ.injective (by rw [eq_of_ring_hom_lem_421, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [eq_of_ring_hom_lem_421, map_mul, map_mul, eq_of_ring_hom_lem_421, eq_of_ring_hom_lem_421])
  map_zero' := T.φ.injective (by rw [eq_of_ring_hom_lem_421, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [eq_of_ring_hom_lem_421, map_add, map_add, eq_of_ring_hom_lem_421, eq_of_ring_hom_lem_421])

theorem eq_of_ring_hom_lem_420 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomDef_112 T Ψ h s) = Ψ s := eq_of_ring_hom_lem_421 T Ψ h s

section h_step_46378
variable {T : aux_sym_6157}

def ringHomDef_180 (T : aux_sym_6157) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem aux_eq_lem_2238 (g : T.G) (r : T.R) : ringHomDef_180 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem aux_eq_lem_5824 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem aux_eq_lem_13778 (g : T.G) (y : T.Ω) : ringHomDef_180 T g (ringHomDef_180 T g⁻¹ y) = y := by
  have : ((ringHomDef_180 T g).toRingHom.comp (ringHomDef_180 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [aux_eq_lem_2238, aux_eq_lem_2238, aux_eq_lem_5824]
  exact congrArg (fun ψ => ψ y) this

theorem aux_eq_lem_5660 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.aux_sym_2867 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem aux_lem_13504 {j : ℕ} {f : T.R} (g : T.G) (hf : T.aux_sym_235 j f) : T.aux_sym_235 j (T.ρ g f) :=
  complex_iff_lem_40.2 fun s x => by rw [aux_eq_lem_5660, aux_eq_lem_5660, T.aux_sym_1126, complex_iff_lem_40.1 hf]

theorem aux_mem_lem_2511 (g : T.G) (a : T.F) : ringHomDef_180 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.aux_sym_1453 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.aux_sym_1453 _).2 ⟨j, T.ρ g f, T.ρ g h, aux_lem_13504 g hf, aux_lem_13504 g hh, ?_⟩
  rw [ha, map_div₀, aux_eq_lem_2238, aux_eq_lem_2238]

def ringHomDef_114 (T : aux_sym_6157) (g : T.G) : T.F →+* T.F :=
  ringHomDef_112 T ((ringHomDef_180 T g).toRingHom.comp T.φ) (fun a => aux_mem_lem_2511 g a)

theorem aux_eq_lem_16531 (g : T.G) (a : T.F) : T.φ (ringHomDef_114 T g a) = ringHomDef_180 T g (T.φ a) :=
  eq_of_ring_hom_lem_420 T _ _ a

theorem aux_iff_lem_374 (T : aux_sym_6157) : ∀ g : T.G, ∃ π, aux_sym_5800 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨ringHomDef_114 T g⁻¹, fun a => aux_eq_lem_16531 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, aux_sym_7270, h_step_53698, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, aux_mem_lem_821 _, T.ρ g h, aux_mem_lem_821 _, aux_lem_13504 g aux_sym_7270, aux_lem_13504 g h_step_53698,
      by rwa [T.aux_sym_2867], ?_, by rw [T.aux_sym_2867, T.aux_sym_2867]; exact hc⟩
    rw [aux_eq_lem_16531] at ha
    have := congrArg (ringHomDef_180 T g) ha
    rwa [map_mul, aux_eq_lem_13778, aux_eq_lem_2238, aux_eq_lem_2238] at this
  · rintro ⟨j, f, -, h, -, aux_sym_7270, h_step_53698, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, aux_mem_lem_821 _, T.ρ g⁻¹ h, aux_mem_lem_821 _, aux_lem_13504 g⁻¹ aux_sym_7270, aux_lem_13504 g⁻¹ h_step_53698,
      by rwa [aux_eq_lem_5660, inv_inv], ?_, by rw [aux_eq_lem_5660, aux_eq_lem_5660, inv_inv]; exact hc⟩
    rw [aux_eq_lem_16531, ← aux_eq_lem_2238, ← aux_eq_lem_2238, ← map_mul, ha]

theorem aux_ne_zero_lem_710 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem aux_mem_lem_2181 (m : T.aux_sym_6412) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.aux_sym_1453 _).2 ⟨1, m.z l, m.z i0, m.aux_sym_7014 l, m.aux_sym_7014 i0, rfl⟩

def ringHomDef_173 (m : T.aux_sym_6412) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (aux_mem_lem_2181 m i0 l))

theorem aux_eq_lem_16072 (m : T.aux_sym_6412) (i0 l : m.κ) : T.φ (ringHomDef_173 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (aux_mem_lem_2181 m i0 l))

theorem sum_eq_of_derivation_finset_lem_2 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem sum_eq_of_derivation_lem_23 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_eq_of_derivation_finset_lem_2]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sum_eq_of_derivation_lem_12 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, sum_eq_of_derivation_lem_23 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_eq_of_derivation_lem_23 D (t j), sum_eq_of_derivation_lem_23 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (sum_eq_of_derivation_lem_23 D a).symm

theorem aux_exists_lem_298 (m : T.aux_sym_6412) (x : T.X) : ∃ c : AuxStruct245 m T.n, c.AuxStruct101 x := by
  obtain ⟨I, hI, -⟩ := m.aux_sym_8220 x
  let t : Fin T.n → T.F := fun b => ringHomDef_173 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => aux_eq_lem_16072 m (I 0) (I b.succ))
    rw [aux_sym_6157.aux_sym_10069, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨aux_eq_lem_16072 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_eq_of_derivation_finset_lem_2]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem eq_zero_of_derivation_ring_hom_lem_7 {K : Type} [Field K] (ψ : aux_sym_4014 →+* K) (D : Derivation ℤ K K) (q : aux_sym_4014) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have h_step_21353 : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, h_step_21353, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem aux_eq_lem_1476 (m : T.aux_sym_6412) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem aux_eq_lem_16359 (m : T.aux_sym_6412) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : ringHomDef_114 T γ (ringHomDef_173 m i0 l) = ringHomDef_173 m i0 l :=
  T.φ.injective (by rw [aux_eq_lem_16531, aux_eq_lem_16072, map_div₀, aux_eq_lem_2238, aux_eq_lem_2238, aux_eq_lem_1476 m hγ, aux_eq_lem_1476 m hγ])

theorem aux_eq_lem_9935 (γ : T.G) (a : T.F) : ringHomDef_114 T γ (ringHomDef_114 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [aux_eq_lem_16531, aux_eq_lem_16531, aux_eq_lem_13778])

theorem eq_of_derivation_lem_437 (m : T.aux_sym_6412) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : ringHomDef_114 T γ⁻¹ a = a) : ringHomDef_114 T γ (d i a) = d i a := by
  have h_step_51405 : ∀ b, ringHomDef_114 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [aux_eq_lem_16531, ht, map_div₀, aux_eq_lem_2238, aux_eq_lem_2238, aux_eq_lem_1476 m (inv_mem hγ), aux_eq_lem_1476 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => ringHomDef_114 T γ (d i (ringHomDef_114 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show ringHomDef_114 T γ (d i (ringHomDef_114 T γ⁻¹ (a * b))) = a • ringHomDef_114 T γ (d i (ringHomDef_114 T γ⁻¹ b)) + b • ringHomDef_114 T γ (d i (ringHomDef_114 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aux_eq_lem_9935, aux_eq_lem_9935,
        smul_eq_mul, smul_eq_mul])
  have h_step_52397 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show ringHomDef_114 T γ (d i (ringHomDef_114 T γ⁻¹ (t b))) = _
    rw [h_step_51405, hdt]
    split_ifs <;> simp
  have h := sum_eq_of_derivation_lem_12 rfl t d hdt D' a
  simp only [h_step_52397, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = ringHomDef_114 T γ (d i a) := by show ringHomDef_114 T γ (d i (ringHomDef_114 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem eq_of_derivation_lem_65 (m : T.aux_sym_6412) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.aux_sym_35 m.Γ ∧ T.aux_sym_235 (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (ringHomDef_173 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := ringHomDef_173 m (I 0) l with hu
  have aux_sym_5952 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have aux_sym_4200 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sum_eq_of_derivation_lem_12 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_step_41489 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact aux_eq_lem_16072 m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, aux_sym_4200 a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.aux_sym_10069 (Function.update t i u) = T.aux_sym_10069 t * (T.φ (d i u)) ^ T.k := by
    rw [aux_sym_6157.aux_sym_10069, aux_sym_6157.aux_sym_10069, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) h_step_41489, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨aux_sym_6612, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h_step_39430 : aux_sym_6612 ∈ T.aux_sym_35 m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← aux_eq_lem_2238, hr0, map_mul, aux_eq_lem_2238, m.aux_sym_4195 I γ hγ, ← aux_eq_lem_16531,
      eq_of_derivation_lem_437 m I t d ht hdt hγ i u (aux_eq_lem_16359 m (inv_mem hγ) (I 0) l)]
  have h_step_50420 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply aux_sym_5952
    have hj := m.jac I t ht
    rw [aux_sym_6157.aux_sym_10069, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨aux_sym_7167, f1, g1, hf1, hg1, he1⟩ :=
    (T.aux_sym_1453 _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply h_step_50420; rw [he1, map_zero, div_zero]
  have h_step_24945 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_step_34109 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [aux_sym_6157.aux_sym_10069, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_step_24945]
  have h_step_38989 : T.aux_sym_235 (T.k * (T.n + 1) + 1) (m.J I) := by
    apply aux_lem_28023 hg10 hg1
    rw [h_step_34109, show T.k * (T.n + 1) + 1 + aux_sym_7167 = 1 * (T.k * (T.n + 1)) + (1 + aux_sym_7167) by ring]
    exact aux_lem_10646 (aux_lem_25915 (m.aux_sym_7014 (I 0)) _) (aux_lem_10646 T.aux_sym_5277.2 hf1)
  have h_step_31450 : T.aux_sym_235 (T.k * (T.n + 1) + 1) aux_sym_6612 := by
    obtain ⟨aux_sym_4350, f2, g2, hf2, hg2, aux_sym_5187⟩ := (T.aux_sym_1453 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_step_21265 : g2 = 0
    · have h0 : aux_sym_6612 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, aux_sym_5187, h_step_21265, map_zero, div_zero, mul_zero]
      rw [h0]; exact aux_lem_13168 _
    · apply aux_lem_28023 h_step_21265 hg2
      have h1 : aux_sym_6612 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, aux_sym_5187, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_step_21265)]
      rw [h1]; exact aux_lem_10646 h_step_38989 hf2
  exact ⟨aux_sym_6612, h_step_39430, h_step_31450, by rw [hr0, mul_comm]⟩

theorem mvpoly_eval_eq_of_ring_hom_lem_13 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem mvpoly_aeval_eq_lem_108 (m : T.aux_sym_6412) (x : T.X) (Q : MvPolynomial m.κ aux_sym_4014) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem mvpoly_aeval_lem_72 (m : T.aux_sym_6412) {Q : MvPolynomial m.κ aux_sym_4014} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.aux_sym_235 i (MvPolynomial.aeval m.z Q) := complex_iff_lem_40.2 fun s x => by
  rw [mvpoly_aeval_eq_lem_108, mvpoly_aeval_eq_lem_108]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [complex_iff_lem_40.1 (m.aux_sym_7014 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvpoly_eval_eq_of_ring_hom_lem_13 _ _ _ hQ]

def ringHomAlgHomDef_51 (T : aux_sym_6157) : aux_sym_4014 →+* T.F :=
  ringHomDef_112 T (T.ι.comp (algebraMap aux_sym_4014 T.R)) (fun q => (T.aux_sym_1453 _).2 ⟨0, algebraMap aux_sym_4014 T.R q, 1, alg_hom_lem_59 q, aux_lem_5287,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem alg_hom_eq_lem_40 (q : aux_sym_4014) : T.φ (ringHomAlgHomDef_51 T q) = T.ι (algebraMap aux_sym_4014 T.R q) := eq_of_ring_hom_lem_420 T _ _ q


end h_step_46378

section h_step_50889
variable {T : aux_sym_6157}

theorem sum_eq_lem_942 (m : T.aux_sym_6412) (u : T.X → T.R) (hu : ∀ x, u x ∈ T.aux_sym_35 m.Γ ∧ T.ev x (u x) ≠ 0) :
    ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aux_sym_35 m.Γ) ∧
      m.aux_sym_176 c ^ k = ∑ j, b j * u (x j) := by
  classical
  have hrep : ∀ x, ∃ P : MvPolynomial m.κ aux_sym_4014, MvPolynomial.aeval m.z P = u x := fun x => by
    have h1 : u x ∈ (MvPolynomial.aeval (R := aux_sym_4014) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full _).1 (hu x).1
    exact (AlgHom.mem_range _).1 h1
  choose aux_sym_703 hPx using hrep
  have h_step_43806 : ∀ c ∈ m.χ, MvPolynomial.monomial c (1 : aux_sym_4014) ∈
      (RingHom.ker (MvPolynomial.aeval (R := aux_sym_4014) m.z) ⊔ Ideal.span (Set.range aux_sym_703)).radical := by
    intro c hc
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => ?_
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    by_contra aux_sym_8036
    have hsupp : ∀ i ∈ c.support, w i ≠ 0 := by
      intro i hi h0; apply aux_sym_8036
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero hi (by rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x', hx'⟩ := (m.aux_sym_8060 w).2 ⟨⟨c, hc, hsupp⟩, fun P hP => hw P (Ideal.mem_sup_left (RingHom.mem_ker.2 hP))⟩
    have h0 := hw (aux_sym_703 x') (Ideal.mem_sup_right (Ideal.subset_span ⟨x', rfl⟩))
    apply (hu x').2
    rw [← hPx x', mvpoly_aeval_eq_lem_108, ← hx']
    exact h0
  have hc : ∀ c ∈ m.χ, ∃ (k : ℕ) (T' : Finset (MvPolynomial m.κ aux_sym_4014)), (T' : Set _) ⊆ Set.range aux_sym_703 ∧
      ∃ p ∈ RingHom.ker (MvPolynomial.aeval (R := aux_sym_4014) m.z), ∃ q ∈ Submodule.span (MvPolynomial m.κ aux_sym_4014) (T' : Set _),
        p + q = (MvPolynomial.monomial c (1 : aux_sym_4014)) ^ k := by
    intro c hc
    obtain ⟨k, hk⟩ := h_step_43806 c hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hk
    obtain ⟨T', hT', h_step_38262⟩ := Submodule.mem_span_finite_of_mem_span hq
    exact ⟨k, T', hT', p, hp, q, h_step_38262, hpq⟩
  choose! aux_sym_5653 aux_sym_3296 h_step_13241 pc hpc qc hqc h_step_9184 using hc
  let aux_sym_7257 : Finset (MvPolynomial m.κ aux_sym_4014) := m.χ.biUnion aux_sym_3296
  have h_step_44808 : ∀ t : aux_sym_7257, ∃ x, aux_sym_703 x = t.1 := by
    intro t
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 t.2
    exact h_step_13241 c hc htc
  choose aux_sym_6249 hxt using h_step_44808
  refine ⟨aux_sym_7257.card, fun j => aux_sym_6249 (aux_sym_7257.equivFin.symm j), fun c hc => ?_⟩
  have hq' : qc c ∈ Submodule.span (MvPolynomial m.κ aux_sym_4014) (aux_sym_7257 : Set _) :=
    Submodule.span_mono (fun t ht => Finset.mem_biUnion.2 ⟨c, hc, ht⟩) (hqc c hc)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hq'
  refine ⟨aux_sym_5653 c, fun j => MvPolynomial.aeval m.z (f (aux_sym_7257.equivFin.symm j).1), fun j => ?_, ?_⟩
  · exact (m.full _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  · have h1 := congrArg (MvPolynomial.aeval (R := aux_sym_4014) m.z) (h_step_9184 c hc)
    rw [map_add, RingHom.mem_ker.1 (hpc c hc), zero_add, ← hf, map_pow, MvPolynomial.aeval_monomial, map_one,
      one_mul, map_sum] at h1
    unfold aux_sym_6157.aux_sym_6412.aux_sym_176
    rw [← h1, ← Finset.sum_coe_sort aux_sym_7257, ← (aux_sym_7257.equivFin.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    show MvPolynomial.aeval m.z (aux_sym_7257.equivFin.symm j).1 = u (aux_sym_6249 (aux_sym_7257.equivFin.symm j))
    rw [← hPx, hxt]

theorem aux_mem_lem_2711 (m : T.aux_sym_6412) {n : ℕ} (a : AuxStruct8 m n) : a.u ∈ T.aux_sym_35 m.Γ := by
  obtain ⟨-, c, -, u', hu, hsub⟩ := a.hu
  have aux_sym_446 : Subring.closure (algebraMap aux_sym_4014 T.R '' (a.cs : Set aux_sym_4014) ∪ Set.range m.z) ≤
      (Algebra.adjoin aux_sym_4014 (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hu' : u' ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := aux_sym_446 (hsub (Set.mem_insert _ _))
  have aux_sym_5952 : m.J a.I ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := aux_sym_446 (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz : ∀ i, m.z i ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have h_step_16576 : m.aux_sym_176 c ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := by
    unfold aux_sym_6157.aux_sym_6412.aux_sym_176; rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _
  rw [hu]
  exact (m.full _).2 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hz _) aux_sym_5952) h_step_16576) hu')

theorem aux_le_lem_9413 (m : T.aux_sym_6412) {n : ℕ} (a : AuxStruct8 m n) (x : T.X) (hx : T.ev x a.u ≠ 0)
    (h_step_18726 : T.ev x (m.z (a.I 0)) ≠ 0) : a.A ≤ subringSubgroupDef_3 T m.Γ x := by
  have aux_sym_5944 := aux_ne_zero_lem_710 h_step_18726
  have hfz : ∀ i, m.z i ∈ T.aux_sym_35 m.Γ := fun i γ hγ => aux_eq_lem_1476 m hγ i
  have h_step_24935 : T.aux_sym_235 a.e (m.z (a.I 0) ^ a.e) := by have h := aux_lem_25915 (m.aux_sym_7014 (a.I 0)) a.e; rwa [one_mul] at h
  have h_step_27057 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap aux_sym_4014 T.R q)) '' (a.cs : Set aux_sym_4014) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆ ((subringSubgroupDef_3 T m.Γ x).map T.φ : Set T.Ω) := by
    rintro y (rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨V, hV⟩ := RingHom.mem_range.1 ((T.aux_sym_1453 (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u)).2
        ⟨a.e, _, a.u, h_step_24935, a.hu.1, by rw [map_pow]⟩)
      refine Subring.mem_map.2 ⟨V, ⟨T.ev x (m.z (a.I 0) ^ a.e) / T.ev x a.u, a.e, m.z (a.I 0) ^ a.e,
        mem_of_subgroup_lem_10 (hfz _) _, a.u, aux_mem_lem_2711 m a, h_step_24935, a.hu.1, hx, ?_, div_mul_cancel₀ _ hx⟩, hV⟩
      rw [hV, div_mul_cancel₀ _ (aux_ne_zero_lem_710 hx), map_pow]
    · exact Subring.mem_map.2 ⟨ringHomAlgHomDef_51 T q, ⟨T.ev x (algebraMap aux_sym_4014 T.R q), 0, algebraMap aux_sym_4014 T.R q,
        fun γ _ => AlgEquiv.commutes _ _, 1, mem_of_subgroup_lem_18, alg_hom_lem_59 q, aux_lem_5287, by simp,
        by rw [alg_hom_eq_lem_40, map_one, mul_one], by rw [map_one, mul_one]⟩, alg_hom_eq_lem_40 q⟩
    · exact Subring.mem_map.2 ⟨ringHomDef_173 m (a.I 0) i, ⟨T.ev x (m.z i) / T.ev x (m.z (a.I 0)), 1, m.z i, hfz i,
        m.z (a.I 0), hfz _, m.aux_sym_7014 i, m.aux_sym_7014 _, h_step_18726, by rw [aux_eq_lem_16072, div_mul_cancel₀ _ aux_sym_5944], div_mul_cancel₀ _ h_step_18726⟩,
        aux_eq_lem_16072 m (a.I 0) i⟩
  intro f hf
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, hf, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 h_step_27057) h1)
  rwa [← T.φ.injective hbf]

theorem aux_exists_lem_468 (m : T.aux_sym_6412) {n : ℕ} (a : AuxStruct8 m n) (x : T.X) (hx : T.ev x a.u ≠ 0) : ∃ ε, a.aux_sym_6738 x ε := by
  have h_step_18726 : T.ev x (m.z (a.I 0)) ≠ 0 := by
    obtain ⟨-, c, -, u', hu, -⟩ := a.hu
    rw [hu, map_mul, map_mul, map_mul] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have h_step_42221 := aux_le_lem_9413 m a x hx h_step_18726
  exact ⟨(ringHomSubgroupComplexDef_4 T m.Γ x).comp (Subring.inclusion h_step_42221), hx, fun f => aux_sym_800 (Subring.inclusion h_step_42221 f)⟩

theorem aux_lem_2320 (m : T.aux_sym_6412) {n : ℕ} (a : AuxStruct8 m n) : Algebra.FiniteType ℤ a.A := by
  classical
  have hfin : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap aux_sym_4014 T.R q)) '' (a.cs : Set aux_sym_4014) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))).Finite :=
    ((a.cs.finite_toSet.image _).union (Set.finite_range _)).insert _
  have hgr : ∀ y : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap aux_sym_4014 T.R q)) '' (a.cs : Set aux_sym_4014) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0))) : Set T.Ω), ∃ b : a.A, T.φ b = y.1 := fun y => by
    have h1 : y.1 ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure y.2
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    exact ⟨⟨b, hb⟩, hby⟩
  choose g hg using hgr
  haveI := hfin.to_subtype
  refine ⟨⟨(Set.finite_range g).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, f.2, rfl⟩
  rw [a.hA] at h1
  have h2 := (Subring.closure_le (t := (Algebra.adjoin ℤ (Set.range g)).toSubring.map (T.φ.comp a.A.subtype))).2
    (fun y hy => Subring.mem_map.2 ⟨g ⟨y, hy⟩, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩) h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 h2
  have h_step_32983 : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← h_step_32983]
  exact hb

theorem ring_hom_alg_hom_eq_lem_39 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (ε : R →+* ℂ) : ∃ η : S →+* ℂ, ∀ r, η (algebraMap R S r) = ε r := by
  haveI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ε) ⊥ (by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [hinj (hr.trans (map_zero _).symm)]
    exact Ideal.zero_mem _)
  have h_step_49421 : Q.comap (algebraMap R S) = RingHom.ker ε := hQP
  let h_step_18298 : R ⧸ Q.comap (algebraMap R S) →+* ℂ :=
    Ideal.Quotient.lift _ ε (fun r hr => by rw [h_step_49421] at hr; exact hr)
  have h_step_31990 : Function.Injective h_step_18298 :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [h_step_49421])
  letI : Algebra (R ⧸ Q.comap (algebraMap R S)) ℂ := h_step_18298.toAlgebra
  haveI : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 h_step_31990
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  let g := IsAlgClosed.lift (R := R ⧸ Q.comap (algebraMap R S)) (S := S ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
  rfl

theorem ring_hom_complex_eq_lem_31 (τ : aux_sym_4014 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ q : aux_sym_4014, σ (τ q) = q := by
  have hmem : ∀ q : aux_sym_4014, τ q ∈ aux_sym_4014 := fun q => by
    have h1 : IsAlgebraic ℚ (q : ℂ) := (mem_algebraicClosure_iff.1 q.2)
    have h2 : IsAlgebraic ℚ q := (Algebra.IsAlgebraic.isAlgebraic q)
    exact mem_algebraicClosure_iff.2 (h2.algHom τ.toRatAlgHom)
  let aux_sym_1305 : aux_sym_4014 →+* aux_sym_4014 :=
    { toFun := fun q => ⟨τ q, hmem q⟩, map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ a b),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ a b) }
  let f : aux_sym_4014 →ₐ[ℚ] aux_sym_4014 := aux_sym_1305.toRatAlgHom
  have hf : ∀ q, ((f q : aux_sym_4014) : ℂ) = τ q := fun q => rfl
  let τ' : aux_sym_4014 ≃ₐ[ℚ] aux_sym_4014 := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis aux_sym_4014 ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis (K := ℂ) _ hs
  let aux_sym_9724 : Algebra.adjoin aux_sym_4014 (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin aux_sym_4014 (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ'.symm.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ aux_sym_9724, fun q => ?_⟩
  have h1 : τ q = algebraMap (Algebra.adjoin aux_sym_4014 (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap aux_sym_4014 (Algebra.adjoin aux_sym_4014 (Set.range ((↑) : s → ℂ))) (τ' q)) := by
    rw [← hf q]; rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : aux_sym_9724 (algebraMap aux_sym_4014 _ (τ' q)) = algebraMap aux_sym_4014 (Algebra.adjoin aux_sym_4014 (Set.range ((↑) : s → ℂ))) q := by
    simp only [aux_sym_9724, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
    exact τ'.symm_apply_apply q
  rw [h2]; rfl


theorem mvpoly_aeval_eq_lem_100 (m : T.aux_sym_6412) {j : ℕ} {f : T.R} (hf : f ∈ T.aux_sym_35 m.Γ) (aux_sym_7270 : T.aux_sym_235 j f) :
    ∃ P : MvPolynomial m.κ aux_sym_4014, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ aux_sym_4014, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := aux_sym_4014) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := finset_eq_zero_of_sum_lem_3 aux_sym_7270 (fun i => mvpoly_aeval_lem_72 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def mvpolyRingHomEvalDef_7 (m : T.aux_sym_6412) (i0 : m.κ) : MvPolynomial m.κ aux_sym_4014 →+* T.F :=
  MvPolynomial.eval₂Hom (ringHomAlgHomDef_51 T) (fun l => ringHomDef_173 m i0 l)

theorem mvpoly_aeval_eq_lem_50 (m : T.aux_sym_6412) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ aux_sym_4014}
    (hP : P.IsHomogeneous j) : T.φ (mvpolyRingHomEvalDef_7 m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (ringHomAlgHomDef_51 T) = T.ι.comp (algebraMap aux_sym_4014 T.R) := RingHom.ext fun q => alg_hom_eq_lem_40 q
  have hu' : (T.φ ∘ fun l => ringHomDef_173 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, aux_eq_lem_16072, div_eq_inv_mul]
  rw [mvpolyRingHomEvalDef_7, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', mvpoly_eval_eq_of_ring_hom_lem_13 _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]



theorem ring_hom_complex_eq_of_subring_lem {F : Type} [Field F] (aux_sym_5078 : aux_sym_4014 →+* F) (A : Subring F) (ε : A →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (ι : S →+* F) (j : A →+* S) (θ : S →+* ℂ) (σ : ℂ ≃+* ℂ),
      Function.Injective ι ∧ (∀ a, ι (j a) = a.1) ∧ (∀ a, θ (j a) = σ (ε a)) ∧
      ∀ q : aux_sym_4014, IsIntegral ℤ q → ∃ s, ι s = aux_sym_5078 q ∧ θ s = q := by
  classical
  let C : Set F := aux_sym_5078 '' {q | IsIntegral ℤ q}
  let S0 : Subalgebra A F := Algebra.adjoin A C
  have h_step_33049 : ∀ y ∈ C, IsIntegral A y := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : IsIntegral ℤ (aux_sym_5078 q) := hq.map aux_sym_5078.toIntAlgHom
    exact h1.tower_top
  haveI : Algebra.IsIntegral A S0 := Algebra.IsIntegral.adjoin h_step_33049
  have hinj : Function.Injective (algebraMap A S0) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨η, hη⟩ := ring_hom_alg_hom_eq_lem_39 (R := A) (S := S0) hinj ε
  let O := integralClosure ℤ aux_sym_4014
  have hO : ∀ q : O, aux_sym_5078 (algebraMap O aux_sym_4014 q) ∈ S0 := fun q => Algebra.subset_adjoin ⟨q.1, q.2, rfl⟩
  let h_step_15108 : O →+* S0 := (aux_sym_5078.comp (algebraMap O aux_sym_4014)).codRestrict S0 hO
  let g : O →+* ℂ := η.comp h_step_15108
  have hk : RingHom.ker g = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ) (by
    ext n
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, eq_intCast, map_intCast,
      Int.cast_eq_zero])
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).2 hk
  haveI : Algebra.IsAlgebraic ℤ aux_sym_4014 := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := aux_sym_4014)).mpr inferInstance
  haveI : IsFractionRing O aux_sym_4014 := integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := aux_sym_4014)
    (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
  let τ : aux_sym_4014 →+* ℂ := IsFractionRing.lift hg
  obtain ⟨σ, hσ⟩ := ring_hom_complex_eq_lem_31 τ
  refine ⟨S0, inferInstance, S0.val.toRingHom, algebraMap A S0, σ.toRingHom.comp η, σ, Subtype.val_injective,
    fun a => rfl, fun a => by simp [hη], fun q hq => ⟨⟨aux_sym_5078 q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩, rfl, ?_⟩⟩
  have h1 : τ (algebraMap O aux_sym_4014 ⟨q, hq⟩) = g ⟨q, hq⟩ := IsFractionRing.lift_algebraMap hg _
  have h2 : g ⟨q, hq⟩ = η ⟨aux_sym_5078 q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩ := rfl
  show σ (η _) = _
  rw [← h2, ← h1]
  exact hσ q

theorem aux_lem_15154 : Algebra.IsAlgebraic ℤ aux_sym_4014 :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := aux_sym_4014)).mpr inferInstance

theorem eq_of_ring_hom_complex_lem_44 {F S : Type} [Field F] [CommRing S] (aux_sym_5078 : aux_sym_4014 →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hι : Function.Injective ι) (hint : ∀ q : aux_sym_4014, IsIntegral ℤ q → ∃ s, ι s = aux_sym_5078 q ∧ θ s = q)
    (q : aux_sym_4014) (s : S) (hs : ι s = aux_sym_5078 q) : θ s = q := by
  haveI := aux_lem_15154
  obtain ⟨y, hy, aux_sym_4921⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) q).exists_integral_multiple
  obtain ⟨s', hs', h_step_23956⟩ := hint _ aux_sym_4921
  have h1 : ι ((y : S) * s) = ι s' := by rw [map_mul, map_intCast, hs, hs', zsmul_eq_mul, map_mul, map_intCast]
  have h2 := congrArg θ (hι h1)
  rw [map_mul, map_intCast, h_step_23956, zsmul_eq_mul] at h2
  have h3 : (((y : aux_sym_4014) * q : aux_sym_4014) : ℂ) = (y : ℂ) * (q : ℂ) := by push_cast; rfl
  rw [h3] at h2
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy) h2

theorem mvpoly_aeval_ne_zero_of_ring_hom_lem_2 {F S κ : Type} [Field F] [CommRing S] [Fintype κ] (aux_sym_5078 : aux_sym_4014 →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hint : ∀ q : aux_sym_4014, IsIntegral ℤ q → ∃ s, ι s = aux_sym_5078 q ∧ θ s = q) (u : κ → S) (P : MvPolynomial κ aux_sym_4014) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * MvPolynomial.eval₂ aux_sym_5078 (ι ∘ u) P ∧
      θ s = N * MvPolynomial.aeval (θ ∘ u) P := by
  classical
  haveI := aux_lem_15154
  obtain ⟨N, hN, h_step_25440⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (P.support.image fun c => P.coeff c)
  choose! sf h_step_10664 h_step_12199 using hint
  refine ⟨N, hN, ∑ c ∈ P.support, sf (N • P.coeff c) * ∏ l, u l ^ c l, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := h_step_25440 _ (Finset.mem_image_of_mem _ hc)
    rw [map_mul, h_step_10664 _ hi]
    simp only [map_prod, map_pow, zsmul_eq_mul, map_mul, map_intCast, Function.comp_apply]
    ring
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := h_step_25440 _ (Finset.mem_image_of_mem _ hc)
    have h3 : ((N • P.coeff c : aux_sym_4014) : ℂ) = (N : ℂ) * algebraMap aux_sym_4014 ℂ (P.coeff c) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [map_mul, h_step_12199 _ hi, h3]
    simp only [map_prod, map_pow, Function.comp_apply]
    ring


theorem eq_of_ring_hom_alg_hom_lem_23 (m : T.aux_sym_6412) {n : ℕ} (a : AuxStruct8 m n) (f1 f2 : a.A →+* ℂ)
    (hV : ∀ b : a.A, T.φ b = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u → f1 b = f2 b)
    (hc : ∀ q ∈ a.cs, ∀ b : a.A, T.φ b = T.ι (algebraMap aux_sym_4014 T.R q) → f1 b = f2 b)
    (hz : ∀ i, ∀ b : a.A, T.φ b = T.ι (m.z i) / T.ι (m.z (a.I 0)) → f1 b = f2 b) : f1 = f2 := by
  have h_step_27057 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap aux_sym_4014 T.R q)) '' (a.cs : Set aux_sym_4014) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆
      (((f1.eqLocus f2).map (T.φ.comp a.A.subtype) : Subring T.Ω) : Set T.Ω) := by
    intro y hy
    have h1 : y ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure hy
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    refine Subring.mem_map.2 ⟨⟨b, hb⟩, ?_, hby⟩
    show f1 ⟨b, hb⟩ = f2 ⟨b, hb⟩
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
    · exact hV _ hby
    · exact hc q hq _ hby
    · exact hz i _ hby
  ext f
  have h1 : T.φ f.1 ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f.1, f.2, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 h_step_27057) h1)
  have h_step_32983 : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← h_step_32983]
  exact hb

theorem ring_hom_complex_exists_lem_2 (m : T.aux_sym_6412) {n : ℕ} (a : AuxStruct8 m n) (hu0 : a.u ≠ 0) (ε : a.A →+* ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.aux_sym_6738 x (σ.toRingHom.comp ε) := by
  classical
  obtain ⟨S, _, ι, j, θ, σ, hι, h_step_23762, h_step_37815, hint⟩ := ring_hom_complex_eq_of_subring_lem (ringHomAlgHomDef_51 T) a.A ε
  have hcst := eq_of_ring_hom_complex_lem_44 (ringHomAlgHomDef_51 T) ι θ hι hint
  obtain ⟨h_step_12282, c, hc, u', hu, hsub⟩ := a.hu
  have h_step_15446 : m.z (a.I 0) ≠ 0 := by
    intro h; apply hu0; rw [hu, h, zero_mul, zero_mul, zero_mul]
  have aux_sym_5944 : T.ι (m.z (a.I 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_step_15446
  have hU : T.ι a.u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hu0
  have hul : ∀ l, ringHomDef_173 m (a.I 0) l ∈ a.A := fun l => by
    have h1 : T.ι (m.z l) / T.ι (m.z (a.I 0)) ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective (hbe.trans (aux_eq_lem_16072 m (a.I 0) l).symm)]
  let uS : m.κ → S := fun l => j ⟨ringHomDef_173 m (a.I 0) l, hul l⟩
  let W : m.κ → ℂ := θ ∘ uS
  have h_step_21537 : (ι ∘ uS) = fun l => ringHomDef_173 m (a.I 0) l := funext fun l => h_step_23762 _
  have aux_sym_1515 : ∀ P, ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * mvpolyRingHomEvalDef_7 m (a.I 0) P ∧ θ s = N * MvPolynomial.aeval W P := by
    intro P
    obtain ⟨N, hN, s, h1, h2⟩ := mvpoly_aeval_ne_zero_of_ring_hom_lem_2 (ringHomAlgHomDef_51 T) ι θ hint uS P
    exact ⟨N, hN, s, by rw [h1, h_step_21537]; rfl, h2⟩
  have aux_sym_6647 : ∀ P, mvpolyRingHomEvalDef_7 m (a.I 0) P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    obtain ⟨N, hN, s, h1, h2⟩ := aux_sym_1515 P
    rw [hP, mul_zero, ← map_zero ι] at h1
    rw [hι h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Int.cast_ne_zero.2 hN)
  have hrel : ∀ P : MvPolynomial m.κ aux_sym_4014, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    have hsum : (0 : T.R) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, -⟩ := finset_eq_zero_of_sum_lem_3 (aux_lem_13168 0)
      (fun i => mvpoly_aeval_lem_72 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun i hi => aux_sym_6647 _ ?_
    have h2 := h1 i hi
    rw [ite_self] at h2
    apply T.φ.injective
    rw [mvpoly_aeval_eq_lem_50 m (a.I 0) aux_sym_5944 (MvPolynomial.homogeneousComponent_isHomogeneous i P), h2, map_zero, zero_div, map_zero]
  obtain ⟨aux_sym_1315, hPe, h_step_24500⟩ := mvpoly_aeval_eq_lem_100 m (aux_mem_lem_2711 m a) h_step_12282
  obtain ⟨V, h_step_17920, h_step_40040⟩ : ∃ V ∈ a.A, T.φ V = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u := by
    have h1 : T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert _ _)
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    exact ⟨b, hb, hbe⟩
  have h_step_29195 : V * mvpolyRingHomEvalDef_7 m (a.I 0) aux_sym_1315 = 1 := T.φ.injective (by
    rw [map_mul, h_step_40040, mvpoly_aeval_eq_lem_50 m (a.I 0) aux_sym_5944 hPe, h_step_24500, map_one]
    field_simp)
  have h_step_37267 : θ (j ⟨V, h_step_17920⟩) * MvPolynomial.aeval W aux_sym_1315 = 1 := by
    obtain ⟨N, hN, s, h1, h2⟩ := aux_sym_1515 aux_sym_1315
    have h3 : ι (j ⟨V, h_step_17920⟩ * s) = ι (N : S) := by
      rw [map_mul, h_step_23762, h1, map_intCast]
      show V * ((N : T.F) * mvpolyRingHomEvalDef_7 m (a.I 0) aux_sym_1315) = N
      rw [mul_left_comm, h_step_29195, mul_one]
    have h4 := congrArg θ (hι h3)
    rw [map_mul, h2, map_intCast, mul_left_comm] at h4
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (h4.trans (mul_one _).symm)
  have h_step_15484 : MvPolynomial.aeval W aux_sym_1315 ≠ 0 := right_ne_zero_of_mul_eq_one h_step_37267
  have aux_sym_446 : Subring.closure (algebraMap aux_sym_4014 T.R '' (a.cs : Set aux_sym_4014) ∪ Set.range m.z) ≤
      (Algebra.adjoin aux_sym_4014 (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have aux_sym_8159 : ∀ y ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z), ∃ Q : MvPolynomial m.κ aux_sym_4014, MvPolynomial.aeval m.z Q = y := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact (AlgHom.mem_range _).1 hy
  obtain ⟨aux_sym_4884, h_step_8187⟩ := aux_sym_8159 _ (aux_sym_446 (hsub (Set.mem_insert _ _)))
  obtain ⟨aux_sym_6486, h_step_21208⟩ := aux_sym_8159 _ (aux_sym_446 (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h_step_32599 : MvPolynomial.aeval m.z (MvPolynomial.X (a.I 0) * aux_sym_6486 * MvPolynomial.monomial c 1 * aux_sym_4884) = a.u := by
    rw [hu, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, h_step_8187, h_step_21208, MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
  have h_step_6717 : MvPolynomial.aeval W (MvPolynomial.X (a.I 0) * aux_sym_6486 * MvPolynomial.monomial c 1 * aux_sym_4884) =
      MvPolynomial.aeval W aux_sym_1315 := by
    have h1 := hrel (MvPolynomial.X (a.I 0) * aux_sym_6486 * MvPolynomial.monomial c 1 * aux_sym_4884 - aux_sym_1315)
      (by rw [map_sub, h_step_32599, h_step_24500, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have h_step_16576 : ∀ i ∈ c.support, W i ≠ 0 := by
    have h1 := h_step_6717 ▸ h_step_15484
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul] at h1
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    intro i hi h
    rw [Finsupp.prod_ne_zero_iff] at h2
    exact h2 i hi (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
  obtain ⟨x, hx⟩ := (m.aux_sym_8060 W).2 ⟨⟨c, hc, h_step_16576⟩, hrel⟩
  have h_step_24592 : ∀ P, T.ev x (MvPolynomial.aeval m.z P) = MvPolynomial.aeval W P := fun P => by
    rw [mvpoly_aeval_eq_lem_108, hx]
  have hxu : T.ev x a.u ≠ 0 := by rw [← h_step_24500, h_step_24592]; exact h_step_15484
  have hWx : ∀ i, W i = T.ev x (m.z i) := fun i => congrFun hx i
  have h_step_30850 : W (a.I 0) = 1 := by
    have h1 : ringHomDef_173 m (a.I 0) (a.I 0) = 1 := T.φ.injective (by rw [aux_eq_lem_16072, div_self aux_sym_5944, map_one])
    have h2 : (⟨ringHomDef_173 m (a.I 0) (a.I 0), hul _⟩ : a.A) = 1 := Subtype.ext h1
    show θ (j ⟨_, hul _⟩) = 1
    rw [h2, map_one, map_one]
  have hx0 : T.ev x (m.z (a.I 0)) = 1 := by rw [← hWx, h_step_30850]
  have h_step_18726 : T.ev x (m.z (a.I 0)) ≠ 0 := by rw [hx0]; exact one_ne_zero
  have h_step_42221 := aux_le_lem_9413 m a x hxu h_step_18726
  have hfz : ∀ i, m.z i ∈ T.aux_sym_35 m.Γ := fun i γ hγ => aux_eq_lem_1476 m hγ i
  have key : ∀ b : a.A, Val m.Γ x b.1 (σ (ε b)) →
      ((ringHomSubgroupComplexDef_4 T m.Γ x).comp (Subring.inclusion h_step_42221)) b = (σ.toRingHom.comp ε) b :=
    fun b hb => eq_of_complex_lem_106 (aux_sym_800 (Subring.inclusion h_step_42221 b)) hb
  have heq : (ringHomSubgroupComplexDef_4 T m.Γ x).comp (Subring.inclusion h_step_42221) = σ.toRingHom.comp ε := by
    refine eq_of_ring_hom_alg_hom_lem_23 m a _ _ (fun b hb => key b ?_) (fun q hq b hb => key b ?_) (fun i b hb => key b ?_)
    · have h_step_35645 : b = ⟨V, h_step_17920⟩ := Subtype.ext (T.φ.injective (hb.trans h_step_40040.symm))
      have h_step_24935 : T.aux_sym_235 a.e (m.z (a.I 0) ^ a.e) := by have h := aux_lem_25915 (m.aux_sym_7014 (a.I 0)) a.e; rwa [one_mul] at h
      refine ⟨a.e, _, mem_of_subgroup_lem_10 (hfz _) _, a.u, aux_mem_lem_2711 m a, h_step_24935, h_step_12282, hxu, ?_, ?_⟩
      · rw [hb, div_mul_cancel₀ _ hU, map_pow]
      · rw [← h_step_37815, h_step_35645, ← h_step_24500, h_step_24592, h_step_37267, map_pow, hx0, one_pow]
    · have hbq : b.1 = ringHomAlgHomDef_51 T q := T.φ.injective (hb.trans (alg_hom_eq_lem_40 q).symm)
      have hθ : θ (j b) = q := hcst q (j b) (by rw [h_step_23762]; exact hbq)
      refine ⟨0, algebraMap aux_sym_4014 T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, mem_of_subgroup_lem_18, alg_hom_lem_59 q, aux_lem_5287,
        by rw [map_one]; exact one_ne_zero, by rw [hb, map_one, mul_one], ?_⟩
      rw [← h_step_37815, hθ, map_one, mul_one, AlgHom.commutes]
      rfl
    · have hbu : b = ⟨ringHomDef_173 m (a.I 0) i, hul i⟩ :=
        Subtype.ext (T.φ.injective (hb.trans (aux_eq_lem_16072 m (a.I 0) i).symm))
      refine ⟨1, m.z i, hfz i, m.z (a.I 0), hfz _, m.aux_sym_7014 i, m.aux_sym_7014 _, h_step_18726, by rw [hb, div_mul_cancel₀ _ aux_sym_5944], ?_⟩
      rw [← h_step_37815, hbu, hx0, mul_one]
      exact hWx i
  refine ⟨σ, x, hxu, fun f => ?_⟩
  have h := RingHom.congr_fun heq f
  rw [← h]
  exact aux_sym_800 (Subring.inclusion h_step_42221 f)

end h_step_50889

theorem aux_lem_17605 : auxDef_2992 := fun T m n =>
  ⟨fun a => ⟨aux_lem_2320 m a, aux_exists_lem_468 m a, fun hu0 ε => ring_hom_complex_exists_lem_2 m a hu0 ε⟩, fun u hu => sum_eq_lem_942 m u hu⟩

end aux_sym_6671.aux_sym_7961
