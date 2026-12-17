module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldLe211
public import Proofs.ZMod.ZmodPrimeNnreal24
public import Proofs.Measure.MeasureGaloisNumberFieldExists14
public import Proofs.Measure.MeasureGaloisNumberFieldLe261
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureSubgroupZmodEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs4660
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_10595
open aux_sym_4249.AuxNs4096
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}

theorem zmod_of_nnreal_lem_27 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, AuxNs5949 n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ aux_decl_165 p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E)
    (hi : Indep E Z) :
    Cone.aux_decl_413 S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • aux_sym_9505 W Z =
      Cone.aux_decl_413 S n a E ⊞₂ ϱ • aux_sym_9505 W Z := by
  classical
  obtain ⟨h_step_42058, hi'⟩ := hi.aux_sym_4519 hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := eq_of_nnreal_lem_301 (Cone.aux_lem_11819 S ha).eqv (Cone.of_nnreal_lem_357 S ha h1) h_step_42058 hi' fun d α => κ α d
  have h_step_40667 : ∀ α, AuxNs2909 fun ω => E ω α := fun α =>
    hE.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have h_step_14909 : Cone.aux_decl_413 S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.aux_decl_413 S n a E :=
    aux_eq_lem_11186 fun α _ => Cone.eq_of_zmod_lem_334 S (ha α) (u α) (h_step_40667 α)
  rw [h_step_14909] at key
  exact key

end h_step_10595

theorem alg_hom_zmod_exists_of_card_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (h_step_8840 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} (hX : AuxNs2909 fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n ε₀ E (fun α => w.algHomDef_175 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, aux_sym_4709, h_step_7463, h_step_23585, hpr⟩ := card_sum_le_lem_56 (σ := ν) (m := m) (fun _ => w.aux_decl_33 1)
    (q := q) (X := X) hX aux_sym_5944 hXZ h_step_8840
  let e2 : ((α : ν) → aux_sym_8728 w.D m × (w.D → Fin (q α / m))) ≃
      (ν → aux_sym_8728 w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have aux_sym_4641 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_7463 e2
  have hF : AuxNs2909 fun o (u : ν) => F u o :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E' := fun o (u : ν) => aux_sym_4709 u o) aux_sym_4641
  let aux_sym_6104 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_zmod_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (sumDef_37 (w.aux_decl_33 1) aux_sym_6104) := w.alg_hom_bijective_lem hP n
  refine ⟨fun i o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert of_ring_hom_zmod_lem_2 (w.aux_decl_33 1) aux_sym_6104 hb hF
  · have hrd : ∀ a, w.aux_sym_3555 P n a = w.ring_hom_zmod_fld P hP n a := fun a => by rw [AuxNs1686.aux_sym_3555, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.aux_sym_3555 P n (τ' • a) = aux_sym_6104 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, aux_sym_1850 (w.aux_decl_33 1) (X α o) =
        aux_sym_1850 (w.aux_decl_33 1) (F α o) + (m : ℤ) • ∑ j, ((aux_sym_4709 α o j : ℕ) : ℤ) • w.aux_decl_33 1 j →
        sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F α o) τ' = w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o) := by
      intro o ho
      rw [hg, AuxNs1686.algHomDef_175, ho, map_add, map_zsmul, zmod_sum_eq_of_ring_hom_lem]
      simp only [sumDef_37, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc aux_sym_297 (fun o => sumDef_37 (w.aux_decl_33 1) aux_sym_6104 (F α o) τ' ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (X α) o))
        ≤ aux_sym_297 (fun o => aux_sym_1850 (w.aux_decl_33 1) (X α o) ≠
            aux_sym_1850 (w.aux_decl_33 1) (F α o) + (m : ℤ) • ∑ j, ((aux_sym_4709 α o j : ℕ) : ℤ) • w.aux_decl_33 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono h_step_23585 (fun ω ω' h => ?_) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem alg_hom_zmod_exists_of_nnreal_lem (w : AuxNs1686 L) {P : Nat.Primes} (hSp : P ∈ w.aux_sym_5458) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, AuxNs5949 n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → aux_sym_1797 → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.aux_sym_3555 P n (ε α))
    (aux_sym_6518 : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (h_step_35869 : w.algHomZmodDef_5 P n τ₀ E₀ V) (h_step_26938 : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, aux_sym_297 (fun o => V' α o ≠ ε α * V α o + aux_sym_6518 α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n (τ₀ + τ₁) E V' ∧
      (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (A i) (E i)) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z =
        (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (A i) (E₀ i)) ⊞₂ ϱ • aux_sym_9505 (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_step_50981, h_step_41553⟩ := h_step_35869
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.aux_sym_3555 P n (i.2 • aux_sym_6518 i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.aux_sym_4519 h_step_50981 h_step_26938 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.aux_sym_4519 hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have h_step_28441 : AuxNs2909 (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨h_step_28441, fun α σ => ?_⟩, ?_⟩
  · have hb := aux_sym_4249.aux_sym_1256.AuxNs1721.aux_le_lem_2945 (h_step_41553 α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.aux_sym_3555 P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.aux_eq_lem_5339 hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := zmod_of_nnreal_lem_27 (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' h_step_50981 h_step_26938
    have aux_sym_4918 := congrArg (w.core P).aux_decl_62 key
    erw [(w.core P).aux_eq_lem_1073, (w.core P).aux_eq_lem_1073, (w.core P).eq_of_nnreal_lem_250,
      (w.core P).aux_eq_lem_12468 aux_sym_5944] at aux_sym_4918
    simp only [Cone.aux_decl_413, aux_sym_9833.eq_of_finset_lem_235] at aux_sym_4918
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
    exact aux_sym_4918

theorem card_le_lem_414 (w : AuxNs1686 L) {sc : AuxStruct286} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : aux_sym_4209 L}
    (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, hW⟩, -, -, aux_sym_10160⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hT := sc.aux_sym_5686
  have hτ := sc.aux_sym_3445
  have hc1 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_8237 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_step_53852 : 2 * w.aux_sym_9065 ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.aux_sym_9065 - 1)]
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := h_step_13241.trans h_step_49283
  have h_step_49034 : 0 < g.β := by linarith
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_step_17974 (by omega)).trans h_step_38957
  have h_step_166 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left h_step_37521 h_step_49034.le
    rwa [mul_inv_cancel₀ h_step_49034.ne'] at this
  obtain ⟨-, h_step_43370⟩ := sc.aux_sym_7862 P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_step_1237 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_step_43370 m
  have h_step_48348 : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans h_step_1237
  have h_step_40341 : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have h_step_54713 : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_step_48348 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left h_step_1237 (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) h_step_48348
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) h_step_48348) h_step_166
    have aux_sym_7098 : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo h_step_48348) (by linarith)
    have aux_sym_9858 : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left h_step_40341 (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem dist_le_of_alg_hom_zmod_lem_3 (w : AuxNs1686 L) {sd : AuxStruct286} (hc : w.aux_sym_9065 ≤ sd.T) (aux_sym_7472 : w.AuxStruct101 sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, AuxNs5949 sd.n (A i)) {ϱ : ℝ≥0}
    (h_step_2350 : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.AuxNs6522 sd A V' x') (hx : w.AuxNs6522 sd A V x) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (aux_sym_6518 : ν → Δ → 𝓞 L)
    (hV : ∀ i, aux_sym_297 (fun o => V' i o ≠ ε i * V i o + aux_sym_6518 i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sd.n),
      w.algHomZmodDef_5 P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • aux_sym_9505 w.W Z) (x ⊞₂ ϱ • aux_sym_9505 w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.aux_sym_3445
  have key := dist_le_of_alg_hom_zmod_lem hc aux_sym_7472 hx' hx aux_sym_5944 aux_sym_5944 hH hH h_step_2350 h_step_2350 (η := 0) fun P hP => by
    have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.aux_sym_9979 P hP
    have h_step_344 : sd.lo ≤ (P : ℝ) := (sd.aux_sym_7862 P hP).1
    obtain ⟨E₀, h_step_35869, h_step_28384⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.aux_sym_3555 P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, aux_sym_6142, h_step_41603, h⟩ <;> rw [h]
      · exact ⟨1, (w.aux_sym_2873 hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.aux_sym_2873 hSp]
        simp
      · have aux_sym_10693 : k < (P : ℕ) := by exact_mod_cast h_step_41603.trans_le h_step_344
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt aux_sym_6142 aux_sym_10693)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.zmod_eq_lem_144 hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, h_step_29080, hcone⟩ := alg_hom_zmod_exists_of_nnreal_lem w hSp h7 sd.n hs h1 aux_sym_5944 ε hfix u hu aux_sym_6518 E₀ h_step_35869 h_step_28384 hV
    refine ⟨E, E₀, ⟨h_step_29080.1, fun α σ => (h_step_29080.2 α σ).trans (by linarith)⟩,
      ⟨h_step_35869.1, fun α σ => (h_step_35869.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.aux_eq_lem_15641 hSp aux_sym_5944]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end aux_sym_10207.AuxNs205.AuxNs4660
