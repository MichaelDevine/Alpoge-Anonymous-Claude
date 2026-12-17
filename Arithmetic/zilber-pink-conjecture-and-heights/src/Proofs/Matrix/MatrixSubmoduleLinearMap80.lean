import Proofs.Matrix.MatrixDetTrace49

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.Ab
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.H
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_sym_10662 aux_sym_324 aux_sym_7129)
open aux_sym_6671.aux_sym_2902 (aux_sym_6519)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (aux_iff_lem_523 aux_eq_lem_12982)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs457)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_5066)
variable {D : AuxStruct54} {G : Type} [Group G] {ρ : Bool → G →* D.aux_sym_5807 3} {𝒯 : Set (Bool → aux_sym_3583 D.n ℝ)} {A : Set G}

def aux_sym_4184 (R : Type) [CommRing R] : D.aux_sym_5807 3 →* aux_sym_5046 D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.aux_sym_5807 3).subtype)
def aux_sym_3010 {R : Type} [CommRing R] (v : aux_sym_5046 D.n R) : Subgroup (D.aux_sym_5807 3) where
  carrier := {δ | Commute (aux_sym_4184 R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (aux_sym_4184 R).toHomUnits a) h
theorem aux_decl_375 (γ : D.aux_sym_5807 3) : aux_sym_7674 γ⁻¹.1.1 * aux_sym_7674 γ.1.1 = 1 := (aux_eq_lem_10532 γ.1).2
theorem aux_sym_3 (γ : D.aux_sym_5807 3) : aux_sym_7674 γ.1.1 * aux_sym_7674 γ⁻¹.1.1 = 1 := (aux_eq_lem_10532 γ.1).1
theorem aux_eq_lem_4093 (γ : D.aux_sym_5807 3) (x : aux_sym_3583 D.n ℝ) : aux_sym_47 γ.1 (aux_sym_47 γ⁻¹.1 x) = x :=
  (aux_sym_10662 _ _ _).symm.trans ((congrArg (aux_sym_47 · x) (mul_inv_cancel γ.1)).trans (aux_sym_324 x))
theorem aux_sym_10666 (a : aux_sym_3583 D.n ℤ) : aux_sym_7674 (ad D.L ℤ a) = ad D.L ℝ (aux_sym_8218 (aux_sym_7755 a)) := by
  rw [aux_eq_lem_11692, aux_eq_lem_12982]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem aux_le_lem_10351 {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.aux_sym_3085)
include lv
theorem aux_decl_416 (γ : D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem aux_eq_lem_2100 (γ : D.aux_sym_5807 3) (x : aux_sym_3583 D.n ℝ) : ad D.L ℝ (aux_sym_47 γ.1 x) = aux_sym_7674 γ.1.1 * ad D.L ℝ x * aux_sym_7674 γ⁻¹.1.1 := aux_eq_lem_8366 (aux_decl_416 lv γ) x
theorem aux_lem_6357 (γ δ : D.aux_sym_5807 3) (a b : aux_sym_3583 D.n ℝ) (y : aux_sym_5046 D.n ℤ) :
    aux_sym_7674 γ.1.1 * aux_sym_4596 (aux_sym_47 γ⁻¹.1 a) (aux_sym_47 δ⁻¹.1 b) (aux_sym_7674 y) * aux_sym_7674 δ⁻¹.1.1 = aux_sym_4596 a b (aux_sym_7674 (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [aux_eq_lem_13019, aux_eq_lem_13019, aux_eq_lem_2100 lv, aux_eq_lem_2100 lv, inv_inv, inv_inv, aux_eq_lem_1406, aux_eq_lem_1406]
  linear_combination (norm := noncomm_ring) aux_sym_3 γ * ad D.L ℝ a * aux_sym_7674 γ.1.1 * aux_sym_7674 y * aux_sym_7674 δ⁻¹.1.1 -
    aux_sym_7674 γ.1.1 * aux_sym_7674 y * aux_sym_7674 δ⁻¹.1.1 * ad D.L ℝ b * aux_sym_3 δ
theorem aux_sym_7454 (F : AuxStruct302 ρ 𝒯) {i j Λ} (h : AuxNs262 (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : aux_sym_4596 (τ j) (τ i) (aux_sym_7674 y) ∈ submoduleDef_133 Λ)
    (γ : G) : aux_sym_4596 (τ j) (τ i) (aux_sym_7674 ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ submoduleDef_133 Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (aux_mem_lem_1948 hy)) e
  rw [aux_eq_lem_12910, map_inv, map_inv] at k
  exact aux_lem_6357 lv (ρ j γ) (ρ i γ) _ _ y ▸ aux_mem_lem_2444 (h γ) _ k
theorem aux_mem_lem_2634 (F : AuxStruct302 ρ 𝒯) {W : aux_sym_5898 D.n} (h : ∀ γ, ∀ a ∈ W, aux_sym_5088 (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ aux_sym_4713 W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ aux_sym_4713 W := by
  obtain ⟨k, z, aux_sym_7081, sp⟩ := aux_sym_122.submodule_le_lem_3 W
  have i : AuxNs262 (ρ false) (ρ false) (ad D.L ℤ '' {a | aux_sym_7755 a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show aux_sym_7755 _ ∈ W by rw [aux_eq_lem_11509]; exact h γ _ q, aux_eq_lem_8366 (R := ℤ) (aux_decl_416 lv _) a⟩
  obtain ⟨u, hu, e⟩ := mem_of_submodule_linear_map_lem_4 LinearMap.id ((aux_sym_4713 W).map (aux_sym_5248 D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, aux_sym_7515 q, (aux_sym_10666 a).symm⟩) _ (F.key false false _ i t ht t' ht' (aux_sym_5248 D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, aux_sym_7081 i, rfl⟩, aux_sym_10666 _⟩) (sp m))))
  exact aux_injective_lem_139 D.mem (e.trans (aux_eq_lem_5927 _ x).symm) ▸ hu
end

def aux_decl_638 (σ σ' : G →* D.aux_sym_5807 3) (A : Set G) (y : aux_sym_5046 D.n ℤ) : Set (aux_sym_5046 D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem mem_of_submonoid_lem_4 {σ σ' : G →* D.aux_sym_5807 3} {y : aux_sym_5046 D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ aux_decl_638 σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ aux_decl_638 σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem aux_mem_lem_1661 {σ σ' : G →* D.aux_sym_5807 3} {y : aux_sym_5046 D.n ℤ} : y ∈ aux_decl_638 σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem aux_decl_33 {n c : ℕ} {w : Fin n → G} {o : G → aux_sym_5046 D.n ℤ} (hw : ∀ i, AuxNs457 A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, aux_sym_7674 (o γ) ∈ submoduleDef_133 (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ submoduleDef_133 (Set.range (o ∘ w)) = submoduleDef_133 (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (mem_of_submodule_linear_map_lem_4 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem aux_le_lem_7171 (aux_sym_4680 : auxDef_12405) (cg : linIndepDef_5) (D : AuxStruct54) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.aux_sym_5807 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → aux_sym_5701 B y → AuxStruct242 σ A B → AuxStruct242 σ' A B → D.aux_sym_5787 U τ → D.AuxNs244 U N v → (N : ℝ) ≤ B → Stab (aux_sym_4596 τ τ) (aux_decl_638 σ σ' A y) →
      (∀ z ∈ submoduleDef_133 (aux_decl_638 σ σ' A y), Commute z (aux_sym_7674 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ aux_decl_638 σ σ' A y, Commute (aux_sym_3555 l z) (aux_sym_3555 l v)) → l ∣ m := by
  obtain ⟨c₁, aux_sym_4680⟩ := aux_sym_4680 D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aux_sym_4680 G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := aux_decl_33 hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (aux_le_lem_10351 hB _))
    (hN.trans (aux_le_lem_10351 hB _)) (fun i => aux_lem_804 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def aux_sym_10162 : Set (D.aux_sym_5807 3 × D.aux_sym_5807 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def auxDef_12358 : Set (aux_sym_5046 D.n ℤ) := aux_decl_638 (MonoidHom.fst _ _) (MonoidHom.snd _ _) (aux_sym_10162 ρ A) 1
theorem of_submonoid_lem_3 (gen : Submonoid.closure A = ⊤) (j : Bool) : AuxNs262 (ρ j) (ρ false) (auxDef_12358 ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (aux_sym_10162 ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  mem_of_submonoid_lem_4 (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem aux_mem_lem_561 {P : aux_sym_5046 D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ auxDef_12358 ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ auxDef_12358 ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem aux_mem_lem_1913 {l : ℕ} {v v' : aux_sym_5046 D.n (ZMod l)} (hl : ∀ γ, aux_sym_4184 _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * aux_sym_4184 _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ auxDef_12358 ρ A, Commute (aux_sym_3555 l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ aux_sym_3010 v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := aux_mem_lem_561 (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.aux_sym_5807 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ aux_sym_3010 v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem aux_sym_10700 : auxDef_4591 := fun lv eq un aux_sym_4680 cg D => by
  obtain ⟨c, rr⟩ := aux_le_lem_7171 aux_sym_4680 cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun h_step_1658 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := of_submonoid_lem_3 (ρ := ρ) gen
    have aux_sym_6682 : Stab (aux_sym_4596 b b) (auxDef_12358 ρ A) := mem_of_submodule_linear_map_lem_4 _ _ (aux_mem_lem_561
      (by rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => aux_sym_7454 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (aux_sym_10162 ρ A) 1 B U _ N v hB (aux_lem_804 aux_lem_5066 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_1658 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => aux_eq_lem_12910 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (aux_sym_6682 y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, aux_sym_6513, sub_zero] at k)).symm⟩) fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l v' hl => aux_sym_9946 l (aux_mem_lem_1913 hl)⟩
    rw [aux_eq_lem_2100 lv]
    refine aux_mem_lem_2444 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (aux_mem_lem_1948 aux_mem_lem_1661)
    rwa [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_sym_6328, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : AuxNs262 (ρ false) (ρ false) (aux_decl_638 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => mem_of_submonoid_lem_4 (top γ)
    have aux_sym_4629 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have aux_sym_9323 : Stab (aux_sym_4596 (s false) (s false)) (aux_decl_638 (ρ false) (ρ false) A (ρ false T).1.1) := mem_of_submodule_linear_map_lem_4 _ _ fun z hz => by
      obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := F.split
      rw [← aux_eq_lem_12910 _ _ Z Z]
      refine add_mem (aux_sym_619 _ st s hs _ (aux_mem_lem_1948 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := aux_eq_lem_2100 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [aux_sym_7014] at this
      simp only [aux_sym_4629]
      rw [aux_eq_lem_13019, congrArg (· * aux_sym_7674 _) this, mul_assoc, aux_decl_375, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN aux_sym_9323).imp (fun h => ⟨s false - aux_sym_47 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, aux_sym_1112, aux_sym_9946⟩ => ⟨m, m1, aux_sym_1112, fun l hl => aux_sym_9946 l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ aux_sym_3010 (aux_sym_7674 v) := h _ (aux_mem_lem_1948 ⟨γ, top γ, rfl⟩)
      have m' : Commute (aux_sym_7674 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (aux_sym_7674 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (aux_mem_lem_2444 (st γ) _ (aux_sym_9323 _ (aux_mem_lem_1948 aux_mem_lem_1661)))).mul_left m'
      rw [aux_eq_lem_1406, aux_eq_lem_1406, aux_eq_lem_13019, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (aux_sym_7674 (ρ false γ).1.1), aux_decl_375, mul_one,
        mul_assoc (aux_sym_7674 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), aux_sym_3, mul_one, ← aux_eq_lem_2100 lv, ← aux_sym_6328, ← aux_eq_lem_2100 lv] at this
      exact this
    · rw [mulVec_sub, aux_sym_6513, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (aux_sym_122.aux_sym_7798 (aux_decl_416 lv _) hn.1)).1 k
      have aux_sym_9569 : ∀ k : ℕ, s false = aux_sym_47 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (aux_sym_324 _).symm
        | succ k ih => rw [pow_succ, aux_sym_10662, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (aux_sym_9569 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [aux_sym_4629] using hl γ

variable {U V W : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}
theorem aux_iff_lem_1866 : x ∈ aux_sym_4713 (aux_sym_6519 D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ aux_sym_8218 a ∈ aux_sym_4713 U :=
  ⟨fun h a m => aux_lem_33201.2 fun φ => by rw [aux_eq_lem_3564, aux_eq_lem_10312]; exact neg_mem (aux_iff_lem_523.1 (aux_lem_33201.1 h φ) a m),
    fun h => aux_lem_33201.2 fun φ => aux_iff_lem_523.2 fun a m => by rw [aux_eq_lem_10312, ← aux_eq_lem_3564]; exact neg_mem (aux_lem_33201.1 (h a m) φ)⟩
theorem aux_lem_2648 : D.Sub (aux_sym_6519 D U U) := fun u p u' p' => aux_iff_lem_523.2 fun c k => by
  rw [aux_sym_211, aux_eq_lem_10312 u]
  exact add_mem (aux_iff_lem_523.1 p' _ (aux_iff_lem_523.1 p c k)) (neg_mem (aux_iff_lem_523.1 p _ (aux_iff_lem_523.1 p' c k)))
theorem aux_mem_lem_1698 (pf : D.aux_sym_1508 V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ aux_sym_6519 D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [aux_sym_211, aux_eq_lem_10312 (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (aux_iff_lem_523.1 (h b p) c (le q))) (aux_iff_lem_523.1 (h c q) b (le p))) (pf.ge m)
theorem aux_decl_300 (a : D.aux_sym_7570 U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : aux_sym_4713 (aux_sym_6519 D U U) ⊓ D.pp y ≤ aux_sym_4713 W := fun x m => by
  rw [← neg_mem_iff, ← aux_eq_lem_12914 a.1 m.2, aux_eq_lem_10312 y x]
  exact mem_of_submodule_lem_51 (fun u p u' q => aux_sym_7515 (b u p u' q)) y a.2.2 _ (neg_mem (aux_sym_10238 (aux_iff_lem_1866.1 m.1) y a.2.2))
theorem aux_lem_28690 (t : D.AuxNs458 V y) (o : D.aux_sym_5787 W y) (le : V ≤ W) (h : aux_sym_4713 W ⊓ D.pp y ≤ aux_sym_4713 V) : W ≤ aux_sym_6519 D V V :=
  fun a m => aux_iff_lem_523.2 fun b q => by
  have s := t.1.2.1
  rw [aux_eq_lem_10312]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [aux_sym_211]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := aux_sym_122.aux_mem_lem_2277 o (o.2.2 a m)
    refine aux_eq_lem_7561.ge ⟨x1, comap_iff_of_matrix_lem.2 ?_⟩
    rw [← aux_eq_lem_11692, ← add_sub_cancel_right (ad D.L ℝ (aux_sym_8218 a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 a)), ← aux_sym_5935, sub_mulVec]
    refine sub_mem (h ⟨aux_lem_13239 o.2.1 _ (add_mem (aux_sym_7515 m) c) _ (aux_sym_7129 le x1), ?_⟩) (aux_lem_13239 s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, aux_sym_211, aux_eq_lem_10312 _ y, mulVec_add, aux_eq_lem_12914 (x := ad D.L ℝ y *ᵥ aux_sym_8218 a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, aux_eq_zero_lem_1359,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem aux_sym_216 (lv : F.aux_sym_3085) (F : AuxStruct302 ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.aux_sym_7570 U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, aux_sym_47 (ρ false γ).1 x ∈ aux_sym_4713 U) → x ∈ aux_sym_4713 W) ∧ ∀ t ∈ 𝒯, D.aux_sym_5787 W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ aux_sym_4713 W ↔ ∀ γ, aux_sym_47 (ρ false γ).1 x ∈ aux_sym_4713 U := ⟨⨅ γ, U.comap (aux_sym_5088 (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, aux_iff_lem_1676, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [comap_iff_of_matrix_lem, aux_sym_122.aux_eq_lem_9447]⟩
  have st : ∀ γ, ∀ x ∈ aux_sym_4713 W, aux_sym_47 (ρ false γ).1 x ∈ aux_sym_4713 W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, aux_sym_10662] at this
  have k := @aux_mem_lem_2634 _ _ _ _ _ lv F W fun γ b m => aux_iff_lem_1369.1 (by rw [aux_sym_122.eq_of_matrix_lem_167, aux_sym_122.aux_eq_lem_9447]; exact st γ _ (aux_sym_7515 m))
  have aux_sym_1028 : ∀ (γ : D.aux_sym_5807 3) b c, aux_sym_47 γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (aux_sym_47 γ.1 b) *ᵥ aux_sym_47 γ.1 c := fun γ => aux_sym_10576.aux_sym_1028 (aux_eq_lem_13218 (aux_decl_416 lv γ))
  have le : aux_sym_4713 W ≤ aux_sym_4713 U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, aux_sym_324] at this
  refine ⟨W, aux_sym_2070.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => aux_iff_lem_1369.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← aux_eq_lem_7051, aux_sym_1028]
    exact aux_lem_13239 a.2.1 _ ((mem _).1 (aux_sym_7515 p) γ) _ ((mem _).1 (aux_sym_7515 q) γ)
  · rw [← sub_add_cancel (t false) (s false), aux_sym_5935, add_mulVec]
    refine add_mem (k ht hs (aux_sym_7515 p)) ((mem _).2 fun γ => ?_)
    rw [aux_sym_1028, ← sub_add_cancel (aux_sym_47 (ρ false γ).1 (s false)) (s false), aux_sym_5935, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (aux_sym_7515 p)))) (aux_lem_13239 a.2.1 _ a.2.2 _ ((mem _).1 (aux_sym_7515 p) γ))

theorem aux_lem_5131 : auxDef_1234 := fun lv _ aux_sym_5791 aux_sym_5655 _ _ aux_sym_407 D => by
  obtain ⟨c, aux_sym_407⟩ := aux_sym_407 D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, aux_sym_9368, aux_sym_9616⟩ ha' hd hN hn => ?_⟩
  have aux_sym_5420 : ∀ {U y}, D.aux_sym_5787 U y → D.aux_sym_7570 (aux_sym_6519 D U U) y := fun o => ⟨o.1, aux_lem_2648, aux_iff_lem_1866.2 o.2.2⟩
  obtain ⟨W, le, mem, aux_sym_9307⟩ := aux_sym_216 lv F hs (aux_sym_5420 (aux_lem_4423 ha.1))
  obtain ⟨V, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (aux_sym_5655 D W _).1 (aux_sym_9307 s hs)
  have pf := ((aux_sym_5655 D V _).2 aux_sym_5555).2.1
  have aux_sym_9236 : aux_sym_4713 W ⊓ D.pp (s false) ≤ aux_sym_4713 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_7129 aux_sym_5336)) (by
    rw [finrank_eq_lem_40 (aux_sym_9307 s hs), finrank_eq_lem_40 aux_sym_5555.1]
    exact Nat.mul_le_mul_left 2 ((aux_sym_5791 D W _ (aux_sym_9307 s hs)).2.1 V aux_sym_5555.1 aux_sym_3657.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.aux_decl_364 (s false) := aux_sym_5555.2 _ (aux_lem_32166 hn.1).2.1 ((inf_le_inf_right _ (aux_sym_7129 (aux_sym_5336.trans le))).trans (aux_decl_300 ha.1 ha.2))
  have o' := aux_lem_4423 ha'.1
  have m0 := (((aux_sym_5791 D U' _ o').2.1 _ (aux_lem_4423 (aux_sym_5420 o')) fun _ m => ⟨m.1, aux_sym_7129 (fun a q => aux_iff_lem_523.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (aux_decl_300 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (aux_sym_5420 hn).2.2 (aux_sym_5420 o').2.2⟩
  have aux_sym_1112 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have aux_sym_9946 : D.aux_decl_364 (τ false) ≤ aux_sym_6519 D W W := sInf_le (aux_sym_5420 (aux_sym_9307 τ hτ)).2
  obtain ⟨M, n1, aux_sym_6544⟩ := aux_sym_407 U' V _ N' hn aux_sym_5555.1 aux_sym_1112 (fun z q => aux_mem_lem_1698 pf le_rfl fun a h => aux_lem_28690 aux_sym_5555 (aux_sym_9307 s hs) aux_sym_5336 aux_sym_9236
    (aux_mem_lem_1698 pf aux_sym_5336 (fun a h => aux_sym_9946 (ha'.2 z q a (aux_sym_1112 h))) a h)) pf hd
  refine ⟨V, M, fun h0 => aux_sym_9616 ?_, aux_sym_5555, m1, aux_sym_6544, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (aux_lem_31391 (U := V) (W := ⊥)).2 (fun w k => ?_) (aux_sym_9236 ⟨aux_sym_122.aux_mem_lem_2277 (aux_sym_9307 s hs) (mem x fun γ =>
      aux_iff_lem_1866.2 ((aux_iff_lem_339 p (aux_lem_4423 ha.1) _).1 (aux_sym_9368 γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end aux_sym_6671.aux_sym_4730.Ab
