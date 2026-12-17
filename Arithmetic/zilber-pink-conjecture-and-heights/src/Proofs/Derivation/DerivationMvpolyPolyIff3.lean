import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961

open aux_sym_4702 (aux_sym_6157 aux_sym_4014 aux_sym_10576)

section h_step_4877
variable {T : aux_sym_6157}

theorem complex_iff_lem_18 {j : ℕ} {f : T.R} : T.aux_sym_235 j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem aux_lem_25650 (j : ℕ) : T.aux_sym_235 j 0 := complex_iff_lem_18.2 fun s x => by simp

theorem aux_lem_15338 : T.aux_sym_235 0 1 := complex_iff_lem_18.2 fun s x => by simp

theorem alg_hom_lem_197 (q : aux_sym_4014) : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R q) := complex_iff_lem_18.2 fun s x => by simp

theorem aux_lem_16024 {i j : ℕ} {f g : T.R} (hf : T.aux_sym_235 i f) (hg : T.aux_sym_235 j g) : T.aux_sym_235 (i + j) (f * g) :=
  complex_iff_lem_18.2 fun s x => by rw [map_mul, map_mul, complex_iff_lem_18.1 hf s x, complex_iff_lem_18.1 hg s x, pow_add]; ring

theorem aux_lem_14701 {j : ℕ} {f g : T.R} (hf : T.aux_sym_235 j f) (hg : T.aux_sym_235 j g) : T.aux_sym_235 j (f + g) :=
  complex_iff_lem_18.2 fun s x => by rw [map_add, map_add, complex_iff_lem_18.1 hf s x, complex_iff_lem_18.1 hg s x]; ring

theorem aux_lem_3865 {j : ℕ} {f : T.R} (hf : T.aux_sym_235 j f) : T.aux_sym_235 j (-f) :=
  complex_iff_lem_18.2 fun s x => by rw [map_neg, map_neg, complex_iff_lem_18.1 hf s x]; ring

theorem aux_lem_6890 {j : ℕ} {f : T.R} (hf : T.aux_sym_235 j f) (n : ℕ) : T.aux_sym_235 (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (aux_lem_15338 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact aux_lem_16024 ih hf

theorem aux_eq_zero_lem_1566 {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn aux_sym_4014 id ({f} : Set T.R) := (linearIndepOn_singleton_iff aux_sym_4014).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem finset_eq_zero_of_complex_sum_lem (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem finset_eq_zero_of_sum_lem_2 {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.aux_sym_235 j f) (hg : ∀ i, T.aux_sym_235 i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply finset_eq_zero_of_complex_sum_lem N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := complex_iff_lem_18.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [complex_iff_lem_18.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => aux_eq_zero_lem_1566 fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply aux_eq_zero_lem_1566; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply aux_eq_zero_lem_1566; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem aux_lem_31383 {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.aux_sym_235 j g) (h_step_30175 : T.aux_sym_235 (l + j) (a * g)) : T.aux_sym_235 l a := by
  obtain ⟨N, c, hc, ha⟩ := T.aux_sym_8744 a
  have aux_sym_6647 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi aux_sym_5033
    have hm : c i * g = 0 := by
      apply aux_eq_zero_lem_1566; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (finset_eq_zero_of_complex_sum_lem N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg aux_sym_5033, zero_mul]
        · intro s hs
          have e1 := complex_iff_lem_18.1 h_step_30175 (Units.mk0 s hs) x
          have e2 := complex_iff_lem_18.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have aux_sym_7858 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [complex_iff_lem_18.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := aux_sym_7858
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi aux_sym_5033 => aux_sym_6647 i hi aux_sym_5033)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => aux_sym_6647 i hi (fun h => hl (h ▸ hi)))]
    exact aux_lem_25650 l

theorem mem_of_subgroup_lem_9 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aux_sym_35 A) (hg : g ∈ T.aux_sym_35 A) : f * g ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem mem_of_subgroup_lem_14 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.aux_sym_35 A) (hg : g ∈ T.aux_sym_35 A) : f + g ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem mem_of_subgroup_lem_6 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aux_sym_35 A) : -f ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem mem_of_subgroup_lem_17 {A : Subgroup T.G} : (1 : T.R) ∈ T.aux_sym_35 A := fun γ _ => map_one _
theorem mem_of_subgroup_lem_20 {A : Subgroup T.G} : (0 : T.R) ∈ T.aux_sym_35 A := fun γ _ => map_zero _
theorem mem_of_subgroup_lem {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.aux_sym_35 A) (n : ℕ) : f ^ n ∈ T.aux_sym_35 A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem aux_mem_lem_1802 (f : T.R) : f ∈ T.aux_sym_35 ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem eq_of_complex_lem_459 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem of_complex_lem_29 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_step_36738, h_step_13757, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, mem_of_subgroup_lem_14 (mem_of_subgroup_lem_9 hf hg') (mem_of_subgroup_lem_9 hf' hg), g * g', mem_of_subgroup_lem_9 hg hg',
    aux_lem_14701 (aux_lem_16024 aux_sym_7270 h_step_13757) (by rw [add_comm]; exact aux_lem_16024 h_step_36738 aux_sym_4448), aux_lem_16024 aux_sym_4448 h_step_13757,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem of_complex_lem_104 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_step_36738, h_step_13757, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', mem_of_subgroup_lem_9 hf hf', g * g', mem_of_subgroup_lem_9 hg hg', aux_lem_16024 aux_sym_7270 h_step_36738, aux_lem_16024 aux_sym_4448 h_step_13757,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem of_complex_lem_527 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  refine ⟨j, -f, mem_of_subgroup_lem_6 hf, g, hg, aux_lem_3865 aux_sym_7270, aux_sym_4448, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem aux_lem_4636 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, mem_of_subgroup_lem_20, 1, mem_of_subgroup_lem_17, aux_lem_25650 0, aux_lem_15338, by simp, by simp, by simp⟩

theorem aux_lem_5699 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, mem_of_subgroup_lem_17, 1, mem_of_subgroup_lem_17, aux_lem_15338, aux_lem_15338, by simp, by simp, by simp⟩

theorem aux_sym_3298 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have aux_sym_706 : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply aux_sym_706; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, aux_sym_4448, aux_sym_7270, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_step_4877

def subringSubgroupDef_2 (T : aux_sym_6157) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, of_complex_lem_104 h h'⟩
  one_mem' := ⟨1, aux_lem_5699⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, of_complex_lem_29 h h'⟩
  zero_mem' := ⟨0, aux_lem_4636⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, of_complex_lem_527 h⟩

theorem iff_of_subgroup_lem_9 {T : aux_sym_6157} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ subringSubgroupDef_2 T A x ↔ ∃ c, Val A x a c := Iff.rfl

def ringHomSubgroupComplexDef_5 (T : aux_sym_6157) (A : Subgroup T.G) (x : T.X) : subringSubgroupDef_2 T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := eq_of_complex_lem_459 (Classical.choose_spec (subringSubgroupDef_2 T A x).one_mem) aux_lem_5699
  map_mul' a b := eq_of_complex_lem_459 (Classical.choose_spec (a * b).2) (of_complex_lem_104 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := eq_of_complex_lem_459 (Classical.choose_spec (subringSubgroupDef_2 T A x).zero_mem) aux_lem_4636
  map_add' a b := eq_of_complex_lem_459 (Classical.choose_spec (a + b).2) (of_complex_lem_29 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem aux_sym_7126 {T : aux_sym_6157} {A : Subgroup T.G} {x : T.X} (a : subringSubgroupDef_2 T A x) : Val A x a.1 (ringHomSubgroupComplexDef_5 T A x a) :=
  Classical.choose_spec a.2

theorem ring_hom_subring_iff_of_subgroup_lem_3 (T : aux_sym_6157) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨subringSubgroupDef_2 T A x, ringHomSubgroupComplexDef_5 T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, eq_of_complex_lem_459 (aux_sym_7126 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact aux_sym_7126 ⟨a, ha⟩
  · intro a ha; exact ⟨_, aux_sym_3298 (aux_sym_7126 a) ha⟩

def ringHomDef_99 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem eq_of_ring_hom_lem_451 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomDef_99 T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def ringHomDef_187 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := ringHomDef_99 T Ψ h
  map_one' := T.φ.injective (by rw [eq_of_ring_hom_lem_451, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [eq_of_ring_hom_lem_451, map_mul, map_mul, eq_of_ring_hom_lem_451, eq_of_ring_hom_lem_451])
  map_zero' := T.φ.injective (by rw [eq_of_ring_hom_lem_451, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [eq_of_ring_hom_lem_451, map_add, map_add, eq_of_ring_hom_lem_451, eq_of_ring_hom_lem_451])

theorem eq_of_ring_hom_lem_120 {S : Type} [Ring S] (T : aux_sym_6157) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (ringHomDef_187 T Ψ h s) = Ψ s := eq_of_ring_hom_lem_451 T Ψ h s

section h_step_19763
variable {T : aux_sym_6157}

def ringHomDef_40 (T : aux_sym_6157) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem aux_eq_lem_12294 (g : T.G) (r : T.R) : ringHomDef_40 T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem aux_eq_lem_15959 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem aux_eq_lem_10726 (g : T.G) (y : T.Ω) : ringHomDef_40 T g (ringHomDef_40 T g⁻¹ y) = y := by
  have : ((ringHomDef_40 T g).toRingHom.comp (ringHomDef_40 T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [aux_eq_lem_12294, aux_eq_lem_12294, aux_eq_lem_15959]
  exact congrArg (fun ψ => ψ y) this

theorem aux_eq_lem_3396 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.aux_sym_2867 g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem aux_lem_9060 {j : ℕ} {f : T.R} (g : T.G) (hf : T.aux_sym_235 j f) : T.aux_sym_235 j (T.ρ g f) :=
  complex_iff_lem_18.2 fun s x => by rw [aux_eq_lem_3396, aux_eq_lem_3396, T.aux_sym_1126, complex_iff_lem_18.1 hf]

theorem aux_mem_lem_2053 (g : T.G) (a : T.F) : ringHomDef_40 T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.aux_sym_1453 (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.aux_sym_1453 _).2 ⟨j, T.ρ g f, T.ρ g h, aux_lem_9060 g hf, aux_lem_9060 g hh, ?_⟩
  rw [ha, map_div₀, aux_eq_lem_12294, aux_eq_lem_12294]

def ringHomDef_68 (T : aux_sym_6157) (g : T.G) : T.F →+* T.F :=
  ringHomDef_187 T ((ringHomDef_40 T g).toRingHom.comp T.φ) (fun a => aux_mem_lem_2053 g a)

theorem aux_eq_lem_10169 (g : T.G) (a : T.F) : T.φ (ringHomDef_68 T g a) = ringHomDef_40 T g (T.φ a) :=
  eq_of_ring_hom_lem_120 T _ _ a

theorem aux_iff_lem_510 (T : aux_sym_6157) : ∀ g : T.G, ∃ π, aux_sym_5800 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨ringHomDef_68 T g⁻¹, fun a => aux_eq_lem_10169 g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, aux_sym_7270, h_step_53698, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, aux_mem_lem_1802 _, T.ρ g h, aux_mem_lem_1802 _, aux_lem_9060 g aux_sym_7270, aux_lem_9060 g h_step_53698,
      by rwa [T.aux_sym_2867], ?_, by rw [T.aux_sym_2867, T.aux_sym_2867]; exact hc⟩
    rw [aux_eq_lem_10169] at ha
    have := congrArg (ringHomDef_40 T g) ha
    rwa [map_mul, aux_eq_lem_10726, aux_eq_lem_12294, aux_eq_lem_12294] at this
  · rintro ⟨j, f, -, h, -, aux_sym_7270, h_step_53698, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, aux_mem_lem_1802 _, T.ρ g⁻¹ h, aux_mem_lem_1802 _, aux_lem_9060 g⁻¹ aux_sym_7270, aux_lem_9060 g⁻¹ h_step_53698,
      by rwa [aux_eq_lem_3396, inv_inv], ?_, by rw [aux_eq_lem_3396, aux_eq_lem_3396, inv_inv]; exact hc⟩
    rw [aux_eq_lem_10169, ← aux_eq_lem_12294, ← aux_eq_lem_12294, ← map_mul, ha]

theorem aux_sym_10928 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem aux_mem_lem_2451 (m : T.aux_sym_6412) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.aux_sym_1453 _).2 ⟨1, m.z l, m.z i0, m.aux_sym_7014 l, m.aux_sym_7014 i0, rfl⟩

def ringHomDef_167 (m : T.aux_sym_6412) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (aux_mem_lem_2451 m i0 l))

theorem aux_eq_lem_5674 (m : T.aux_sym_6412) (i0 l : m.κ) : T.φ (ringHomDef_167 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (aux_mem_lem_2451 m i0 l))

theorem sum_eq_of_derivation_finset_lem_3 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem sum_eq_of_derivation_lem_20 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_eq_of_derivation_finset_lem_3]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem sum_eq_of_derivation_lem_14 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, sum_eq_of_derivation_lem_20 (d i) (t b)]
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
        rw [sum_eq_of_derivation_lem_20 D (t j), sum_eq_of_derivation_lem_20 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (sum_eq_of_derivation_lem_20 D a).symm

theorem aux_exists_lem_528 (m : T.aux_sym_6412) (x : T.X) : ∃ c : AuxStruct245 m T.n, c.AuxStruct101 x := by
  obtain ⟨I, hI, -⟩ := m.aux_sym_8220 x
  let t : Fin T.n → T.F := fun b => ringHomDef_167 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => aux_eq_lem_5674 m (I 0) (I b.succ))
    rw [aux_sym_6157.aux_sym_10069, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨aux_eq_lem_5674 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_eq_of_derivation_finset_lem_3]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem eq_zero_of_derivation_ring_hom_lem_2 {K : Type} [Field K] (ψ : aux_sym_4014 →+* K) (D : Derivation ℤ K K) (q : aux_sym_4014) : D (ψ q) = 0 := by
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

theorem aux_eq_lem_10425 (m : T.aux_sym_6412) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem aux_eq_lem_16454 (m : T.aux_sym_6412) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : ringHomDef_68 T γ (ringHomDef_167 m i0 l) = ringHomDef_167 m i0 l :=
  T.φ.injective (by rw [aux_eq_lem_10169, aux_eq_lem_5674, map_div₀, aux_eq_lem_12294, aux_eq_lem_12294, aux_eq_lem_10425 m hγ, aux_eq_lem_10425 m hγ])

theorem aux_eq_lem_8638 (γ : T.G) (a : T.F) : ringHomDef_68 T γ (ringHomDef_68 T γ⁻¹ a) = a :=
  T.φ.injective (by rw [aux_eq_lem_10169, aux_eq_lem_10169, aux_eq_lem_10726])

theorem eq_of_derivation_lem_224 (m : T.aux_sym_6412) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : ringHomDef_68 T γ⁻¹ a = a) : ringHomDef_68 T γ (d i a) = d i a := by
  have h_step_51405 : ∀ b, ringHomDef_68 T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [aux_eq_lem_10169, ht, map_div₀, aux_eq_lem_12294, aux_eq_lem_12294, aux_eq_lem_10425 m (inv_mem hγ), aux_eq_lem_10425 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => ringHomDef_68 T γ (d i (ringHomDef_68 T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show ringHomDef_68 T γ (d i (ringHomDef_68 T γ⁻¹ (a * b))) = a • ringHomDef_68 T γ (d i (ringHomDef_68 T γ⁻¹ b)) + b • ringHomDef_68 T γ (d i (ringHomDef_68 T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aux_eq_lem_8638, aux_eq_lem_8638,
        smul_eq_mul, smul_eq_mul])
  have h_step_52397 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show ringHomDef_68 T γ (d i (ringHomDef_68 T γ⁻¹ (t b))) = _
    rw [h_step_51405, hdt]
    split_ifs <;> simp
  have h := sum_eq_of_derivation_lem_14 rfl t d hdt D' a
  simp only [h_step_52397, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = ringHomDef_68 T γ (d i a) := by show ringHomDef_68 T γ (d i (ringHomDef_68 T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem mem_of_derivation_lem_42 (m : T.aux_sym_6412) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (ringHomDef_167 m (I 0) l) ∈ subringSubgroupDef_2 T m.Γ x := by
  set u := ringHomDef_167 m (I 0) l with hu
  have aux_sym_5952 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have aux_sym_4200 : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => sum_eq_of_derivation_lem_14 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_step_41489 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact aux_eq_lem_5674 m (I 0) l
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
    rw [← aux_eq_lem_12294, hr0, map_mul, aux_eq_lem_12294, m.aux_sym_4195 I γ hγ, ← aux_eq_lem_10169,
      eq_of_derivation_lem_224 m I t d ht hdt hγ i u (aux_eq_lem_16454 m (inv_mem hγ) (I 0) l)]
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
    apply aux_lem_31383 hg10 hg1
    rw [h_step_34109, show T.k * (T.n + 1) + 1 + aux_sym_7167 = 1 * (T.k * (T.n + 1)) + (1 + aux_sym_7167) by ring]
    exact aux_lem_16024 (aux_lem_6890 (m.aux_sym_7014 (I 0)) _) (aux_lem_16024 T.aux_sym_5277.2 hf1)
  have h_step_31450 : T.aux_sym_235 (T.k * (T.n + 1) + 1) aux_sym_6612 := by
    obtain ⟨aux_sym_4350, f2, g2, hf2, hg2, aux_sym_5187⟩ := (T.aux_sym_1453 _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_step_21265 : g2 = 0
    · have h0 : aux_sym_6612 = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, aux_sym_5187, h_step_21265, map_zero, div_zero, mul_zero]
      rw [h0]; exact aux_lem_25650 _
    · apply aux_lem_31383 h_step_21265 hg2
      have h1 : aux_sym_6612 * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, aux_sym_5187, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_step_21265)]
      rw [h1]; exact aux_lem_16024 h_step_38989 hf2
  exact ⟨T.ev x aux_sym_6612 / T.ev x (m.J I), T.k * (T.n + 1) + 1, aux_sym_6612, h_step_39430, m.J I, m.aux_sym_4195 I, h_step_31450, h_step_38989, aux_sym_5952,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ aux_sym_5952⟩

theorem mvpoly_eval_eq_of_ring_hom_lem_4 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem mvpoly_aeval_eq_lem_43 (m : T.aux_sym_6412) (x : T.X) (Q : MvPolynomial m.κ aux_sym_4014) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem mvpoly_aeval_lem_3 (m : T.aux_sym_6412) {Q : MvPolynomial m.κ aux_sym_4014} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.aux_sym_235 i (MvPolynomial.aeval m.z Q) := complex_iff_lem_18.2 fun s x => by
  rw [mvpoly_aeval_eq_lem_43, mvpoly_aeval_eq_lem_43]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [complex_iff_lem_18.1 (m.aux_sym_7014 l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvpoly_eval_eq_of_ring_hom_lem_4 _ _ _ hQ]

def ringHomAlgHomDef_26 (T : aux_sym_6157) : aux_sym_4014 →+* T.F :=
  ringHomDef_187 T (T.ι.comp (algebraMap aux_sym_4014 T.R)) (fun q => (T.aux_sym_1453 _).2 ⟨0, algebraMap aux_sym_4014 T.R q, 1, alg_hom_lem_197 q, aux_lem_15338,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem alg_hom_eq_lem_115 (q : aux_sym_4014) : T.φ (ringHomAlgHomDef_26 T q) = T.ι (algebraMap aux_sym_4014 T.R q) := eq_of_ring_hom_lem_120 T _ _ q

theorem exists_of_complex_lem_31 (m : T.aux_sym_6412) {n : ℕ} (c : AuxStruct245 m n) (x : T.X) (hx : c.AuxStruct101 x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have aux_sym_799 : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have h_step_18726 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have h_step_26359 : T.ι (m.z (I 0)) ≠ 0 := aux_sym_10928 h_step_18726
  have aux_sym_1011 : ∀ l, m.z l ∈ T.aux_sym_35 m.Γ := fun l γ hγ => aux_eq_lem_10425 m hγ l
  have hu : ∀ l, ringHomDef_167 m (I 0) l ∈ subringSubgroupDef_2 T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, aux_sym_1011 l, m.z (I 0), aux_sym_1011 _, m.aux_sym_7014 l, m.aux_sym_7014 _, h_step_18726,
      by rw [aux_eq_lem_5674, div_mul_cancel₀ _ h_step_26359], div_mul_cancel₀ _ h_step_18726⟩
  have aux_sym_7610 : ∀ q, ringHomAlgHomDef_26 T q ∈ subringSubgroupDef_2 T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap aux_sym_4014 T.R q), 0, algebraMap aux_sym_4014 T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, mem_of_subgroup_lem_17,
      alg_hom_lem_197 q, aux_lem_15338, by simp, by rw [alg_hom_eq_lem_115, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ aux_sym_4014, MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) P ∈ subringSubgroupDef_2 T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) P) ∈ subringSubgroupDef_2 T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, eq_zero_of_derivation_ring_hom_lem_2 (ringHomAlgHomDef_26 T) (d i) q]
      exact ⟨aux_sym_7610 q, (subringSubgroupDef_2 T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(subringSubgroupDef_2 T m.Γ x).add_mem hp.1 hq.1, (subringSubgroupDef_2 T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(subringSubgroupDef_2 T m.Γ x).mul_mem hp.1 (hu l), (subringSubgroupDef_2 T m.Γ x).add_mem
        ((subringSubgroupDef_2 T m.Γ x).mul_mem hp.1 (mem_of_derivation_lem_42 m I t d aux_sym_799 hdt x hx' i l)) ((subringSubgroupDef_2 T m.Γ x).mul_mem (hu l) hp.2)⟩
  have h_step_5920 : ∀ {j : ℕ} {f : T.R}, f ∈ T.aux_sym_35 m.Γ → T.aux_sym_235 j f → ∃ P : MvPolynomial m.κ aux_sym_4014,
      T.φ (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf aux_sym_7270
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ aux_sym_4014, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := aux_sym_4014) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := finset_eq_zero_of_sum_lem_2 aux_sym_7270 (fun i => mvpoly_aeval_lem_3 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have h_step_17731 : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (ringHomAlgHomDef_26 T) = T.ι.comp (algebraMap aux_sym_4014 T.R) := RingHom.ext fun q => alg_hom_eq_lem_115 q
    have hu' : (T.φ ∘ fun l => ringHomDef_167 m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, aux_eq_lem_5674, div_eq_inv_mul]
    rw [h_step_17731, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      mvpoly_eval_eq_of_ring_hom_lem_4 _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ h_step_26359)]
  obtain ⟨j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := h_step_5920 hf aux_sym_7270
  obtain ⟨Q, hQ⟩ := h_step_5920 hg aux_sym_4448
  have h_step_52873 : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_step_18726
  have h_step_18299 : Val m.Γ x (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, mem_of_subgroup_lem (aux_sym_1011 _) j, aux_sym_4448, by have h := aux_lem_6890 (m.aux_sym_7014 (I 0)) j; rwa [one_mul] at h, h_step_52873,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ h_step_52873⟩
  have h_step_42869 : MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) Q ≠ 0 := by
    intro h0; apply aux_sym_10928 hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) Q)⁻¹ ∈ subringSubgroupDef_2 T m.Γ x :=
    ⟨_, aux_sym_3298 h_step_18299 (div_ne_zero hgx h_step_52873)⟩
  have ha_mem : a ∈ subringSubgroupDef_2 T m.Γ x := ⟨z, j, f, hf, g, hg, aux_sym_7270, aux_sym_4448, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) Q =
      MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j h_step_26359)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (ringHomAlgHomDef_26 T) (fun l => ringHomDef_167 m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ h_step_42869]
    linear_combination h
  show d i a ∈ subringSubgroupDef_2 T m.Γ x
  rw [hda]
  exact (subringSubgroupDef_2 T m.Γ x).mul_mem ((subringSubgroupDef_2 T m.Γ x).sub_mem (hψ P).2 ((subringSubgroupDef_2 T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end h_step_19763

theorem aux_lem_21571 : auxDef_663 := by
  intro T
  refine ⟨ring_hom_subring_iff_of_subgroup_lem_3 T, aux_iff_lem_510 T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => exists_of_complex_lem_31 m c x hx i a z ha⟩⟩⟩
  · subst hn; exact aux_exists_lem_528 m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact sum_eq_of_derivation_lem_14 rfl t d (fun i b => (ht b).2 i) D a

end aux_sym_6671.aux_sym_7961
