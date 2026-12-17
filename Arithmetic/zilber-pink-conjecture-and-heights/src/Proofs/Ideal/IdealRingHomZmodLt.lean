module
public import Proofs.ZMod.ZmodFinsetCard11
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' aux_sym_3147 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero aux_sym_3147] [NeZero q]

private theorem aux_lt_lem_886 (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem zmod_iff_lem_17 (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := aux_lt_lem_886 a ha
  have hB := aux_lt_lem_886 b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem aux_iff_lem_402 (x y : aux_sym_8728 D (m0 * M * v₁ * v')) :
    (auxDef_12181 (m0 * M) (zmodDef_18 (m0 * M * v₁) x) = auxDef_12181 (m0 * M) (zmodDef_18 (m0 * M * v₁) y) ∧
      auxDef_9061 (m0 * M * v₁) v' x = auxDef_9061 (m0 * M * v₁) v' y) ↔
      (auxDef_7646 m0 M (v₁ * v') x).1 = (auxDef_7646 m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [auxDef_12181, zmodDef_18, auxDef_9061, auxDef_7646, ZMod.val_natCast]
  exact zmod_iff_lem_17 (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem aux_iff_lem_1349 (x y : aux_sym_8728 D (m0 * M * v₁ * v')) :
    auxDef_12181 (m0 * M) x = auxDef_12181 (m0 * M) y ↔ (auxDef_7646 m0 M (v₁ * v') x).1 = (auxDef_7646 m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, auxDef_12181, auxDef_7646]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (aux_lt_lem_886 _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (aux_lt_lem_886 _ (ZMod.val_lt (y j)))]

private theorem zmod_eq_lem_196 (x : aux_sym_8728 D (m0 * M * v₁ * v')) (j : D) :
    (((zmodDef_18 (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [zmodDef_18, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem zmod_eq_of_ideal_lem (c : Module.Basis D ℤ O) {q : ℕ} (z w : aux_sym_8728 D q)
    (h : aux_sym_1850 c z - aux_sym_1850 c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← aux_iff_lem_1756 c m0] at h
  have hj := congrFun h j
  simp only [zmodDef_268, map_sub, Finsupp.coe_sub, Pi.sub_apply, aux_eq_lem_9834, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem ideal_iff_lem_5 {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, aux_sym_1439⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [aux_sym_1439, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem aux_eq_lem_3915 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    zmodDef_268 b q (s - t) = zmodDef_268 b q s - zmodDef_268 b q t := by
  simpa only [aux_eq_lem_477] using map_sub (auxDef_1389 b q) s t

private theorem eq_of_ring_hom_lem_373 (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : aux_sym_8728 D q) : aux_sym_1850 b' x = σ (aux_sym_1850 b x) := by
  simp only [aux_sym_1850, map_sum, map_zsmul, hb']

private theorem ideal_iff_lem_17 [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem aux_le_lem_8420 {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem ideal_iff_of_ring_hom_lem (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def idealZmodDef (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M aux_sym_3147 v' : ℕ) {q : ℕ} (x : aux_sym_8728 D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (aux_sym_1850 b (zmodDef_18 aux_sym_3147 x)), auxDef_12181 (m0 * M) (zmodDef_18 aux_sym_3147 x), auxDef_9061 aux_sym_3147 v' x)

def idealDef_11 (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : aux_sym_8728 D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (aux_sym_1850 b' x), auxDef_12181 (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem of_ideal_ring_hom_lem_12 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (h_step_32601 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (idealZmodDef b 𝔫 m0 M aux_sym_3147 v') =
      Setoid.ker (fun x : aux_sym_8728 D q => (ι (aux_sym_1850 b (zmodDef_208 m0 M x)), auxDef_7646 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_32601
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : aux_sym_8728 D (m0 * M * v₁ * v'), auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (aux_sym_1850 b (zmodDef_18 (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (aux_sym_1850 b (zmodDef_18 (m0 * M * v₁) y)) ↔
        ι (aux_sym_1850 b (zmodDef_208 m0 M x)) = ι (aux_sym_1850 b (zmodDef_208 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, aux_eq_lem_7973 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, aux_eq_lem_7973 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, ideal_iff_lem_5 hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealZmodDef, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y := by
      refine Prod.ext ((aux_iff_lem_402 x y).1 hct) (funext fun j => ?_)
      have hj := zmod_eq_of_ideal_lem b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [zmod_eq_lem_196, zmod_eq_lem_196] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (aux_iff_lem_402 x y).2 (congrArg Prod.fst hr)⟩

theorem of_ideal_ring_hom_lem_22 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (h_step_32601 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (idealDef_11 b' 𝔫 m0 M) =
      Setoid.ker (fun x : aux_sym_8728 D q => (ι (aux_sym_1850 b (zmodDef_208 m0 M x)), auxDef_7646 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_32601
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : aux_sym_8728 D (m0 * M * v₁ * v'), auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (aux_sym_1850 b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (aux_sym_1850 b' y) ↔
        ι (aux_sym_1850 b (zmodDef_208 m0 M x)) = ι (aux_sym_1850 b (zmodDef_208 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, eq_of_ring_hom_lem_373 b b' σ hb' x, eq_of_ring_hom_lem_373 b b' σ hb' y, ← map_sub, aux_eq_lem_7213 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      aux_eq_lem_7213 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      ideal_iff_lem_5 hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealDef_11, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y :=
      Prod.ext ((aux_iff_lem_1349 x y).1 hcell)
        (funext fun j => zmod_eq_of_ideal_lem b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (aux_iff_lem_1349 x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem of_ideal_lem_48 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (h_step_32601 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (idealZmodDef b 𝔫 m0 M aux_sym_3147 v') =
      Setoid.ker (fun x : aux_sym_8728 D q => (zmodDef_268 b N₀ (aux_sym_1850 b (zmodDef_208 m0 M x)), auxDef_7646 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_32601
  have key : ∀ x y : aux_sym_8728 D (m0 * M * v₁ * v'), auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (aux_sym_1850 b (zmodDef_18 (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (aux_sym_1850 b (zmodDef_18 (m0 * M * v₁) y)) ↔
        zmodDef_268 b N₀ (aux_sym_1850 b (zmodDef_208 m0 M x)) = zmodDef_268 b N₀ (aux_sym_1850 b (zmodDef_208 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, aux_eq_lem_7973 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, aux_eq_lem_7973 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, ideal_iff_lem_17, ← aux_iff_lem_1756 b N₀, aux_eq_lem_3915, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealZmodDef, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y := by
      refine Prod.ext ((aux_iff_lem_402 x y).1 hct) (funext fun j => ?_)
      have hj := zmod_eq_of_ideal_lem b _ _ (aux_le_lem_8420 (Ideal.Quotient.eq.1 hc)) j
      rw [zmod_eq_lem_196, zmod_eq_lem_196] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (aux_iff_lem_402 x y).2 (congrArg Prod.fst hr)⟩

theorem of_ideal_ring_hom_lem_21 (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (h_step_32601 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (idealDef_11 b' 𝔫 m0 M) =
      Setoid.ker (fun x : aux_sym_8728 D q => (zmodDef_268 b N₀ (aux_sym_1850 b (zmodDef_208 m0 M x)), auxDef_7646 m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_step_32601
  have key : ∀ x y : aux_sym_8728 D (m0 * M * v₁ * v'), auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (aux_sym_1850 b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (aux_sym_1850 b' y) ↔
        zmodDef_268 b N₀ (aux_sym_1850 b (zmodDef_208 m0 M x)) = zmodDef_268 b N₀ (aux_sym_1850 b (zmodDef_208 m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, eq_of_ring_hom_lem_373 b b' σ hb' x, eq_of_ring_hom_lem_373 b b' σ hb' y, ← map_sub, aux_eq_lem_7213 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      aux_eq_lem_7213 (aux_sym_3147 := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, ideal_iff_lem_17,
      ideal_iff_of_ring_hom_lem, ← aux_iff_lem_1756 b N₀, aux_eq_lem_3915, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [idealDef_11, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : auxDef_7646 m0 M (v₁ * v') x = auxDef_7646 m0 M (v₁ * v') y :=
      Prod.ext ((aux_iff_lem_1349 x y).1 hcell)
        (funext fun j => zmod_eq_of_ideal_lem b' x y (aux_le_lem_8420 (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (aux_iff_lem_1349 x y).2 (congrArg Prod.fst hr)⟩

end Principal

end aux_sym_9833.Field
