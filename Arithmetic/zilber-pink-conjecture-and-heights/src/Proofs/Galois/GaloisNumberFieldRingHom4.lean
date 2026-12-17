module
public import Proofs.Galois.GaloisNumberFieldAlgHom44
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.NumberField.NumberFieldCardLe2
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.Galois.GaloisNumberFieldMatrixEq26
public import Proofs.Measure.MeasureRingHomZmodEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureZmodFilterLe30

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046.GaloisNumberFieldNs116
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs6046

namespace AuxNs27

theorem aux_lem_2270 {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : aux_sym_1797 → ι → A} (hE : AuxNs2909 E) {f : κ → ι}
    (hf : Function.Injective f) : AuxNs2909 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (aux_lem_30302 φ hφ)

theorem aux_lem_28310 {Γ : Type} {i₁ i₂ : Fintype Γ} {E : aux_sym_1797 → Γ} (h : @AuxNs2909 Γ i₁ E) : @AuxNs2909 Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem aux_lem_12366 {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : aux_sym_1797 → A} (hX : AuxNs2909 X) : AuxNs2909 (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (aux_lem_30302 φ hφ)

def auxDef_4092 (n : ℕ) (aux_sym_1930 : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, aux_sym_1930⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem aux_eq_lem_12903 {n : ℕ} (aux_sym_1930 : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : auxDef_4092 n aux_sym_1930 T A s x (⟨0, aux_sym_1930⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, aux_sym_1930⟩, τ)) := by
  simp [auxDef_4092]

theorem aux_eq_lem_3770 {n : ℕ} (aux_sym_1930 : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    auxDef_4092 n aux_sym_1930 T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [auxDef_4092, hk]

theorem aux_surjective_lem_21 (n : ℕ) (aux_sym_1930 : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (auxDef_4092 n aux_sym_1930 T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, aux_sym_1930⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, aux_sym_1930⟩ := Fin.ext h0
    subst hk
    rw [aux_eq_lem_12903]
    simp
  · rw [aux_eq_lem_3770 aux_sym_1930 s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem aux_le_lem_7340 {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_step_16276 : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_37854 : 0 ≤ d * m / Q := by positivity
  have h_step_23455 : 0 ≤ d / u := by positivity
  have h_step_48525 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (h_step_16276.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_step_16276
  have aux_sym_7858 : d * (N / u) = N * (d / u) := by ring
  have aux_sym_5336 := mul_nonneg (sub_nonneg.2 hN) h_step_37854
  have aux_sym_5555 := mul_nonneg (sub_nonneg.2 hN) h_step_23455
  rw [mul_add, aux_sym_7858]
  nlinarith

theorem aux_le_lem_8777 {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (h_step_10494 : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have h_step_37854 : 0 ≤ d * m / Q := by positivity
  have h_step_48525 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ h_step_10494
  have aux_sym_5336 := mul_nonneg (sub_nonneg.2 hN) h_step_37854
  nlinarith

theorem aux_le_lem_1107 {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have h_step_48525 : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have h_step_37854 : 0 ≤ x / Q := by positivity
  have h_step_3918 : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h_step_3918) h_step_37854]
  rwa [div_le_one hQ] at hle

theorem aux_sym_10950 (sc : AuxStruct286) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.aux_sym_5686]
    linarith [sc.aux_sym_2272, sc.aux_sym_5686]
  exact sc.fld_2523.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_le_lem_3099 : (G.aux_sym_447 : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.aux_sym_2665 := G.fld_2980
  have hq : (0 : ℝ) ≤ G.aux_sym_447 := Nat.cast_nonneg _
  calc (G.aux_sym_447 : ℝ) = 1 * 1 * G.aux_sym_447 := by ring
    _ ≤ c ^ 4 * G.aux_sym_2665 * G.aux_sym_447 := by gcongr
    _ ≤ G.B₀ := G.fld_2301

theorem aux_le_lem_6155 (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem aux_ne_lem_158 (aux_sym_1930 : 0 < G.n) :
    AuxNs2909 (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, aux_sym_1930⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, aux_sym_1930⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := aux_sym_1069.aux_lem_17925 G.aux_sym_4795 ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, aux_sym_1930⟩ : Fin G.n)
    (fun k : Fin G.n => aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (aux_sym_3104 (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, aux_sym_1930⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω))))).1 hW
  have hf : auxDef_10189 (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, aux_sym_1930⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, aux_sym_1930⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.aux_sym_491 j ω, G.aux_sym_1100 j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.aux_decl_1006 hI.2.1 hf⟩

end AuxNs27

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_zmod_mem_lem_2 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) {c : ℕ} {g : aux_sym_6503}
    {p₀ : aux_sym_360 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (aux_sym_1930 : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.aux_sym_7269 α) := by
  classical
  intro P hP
  have hP' : P ∈ w.aux_sym_5458 := hF.aux_sym_7415.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.aux_sym_447 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_16276 := AuxNs27.aux_le_lem_3099 G
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.aux_decl_33 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.aux_sym_447 : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.aux_sym_1041 P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have h_step_40041 : (P : ℕ) ^ sc.n ≤ G.aux_sym_447 := by
    have h := AuxNs27.aux_le_lem_1107 aux_sym_1538 hN1 (Nat.cast_nonneg _) hQ (AuxNs27.aux_sym_10950 sc) hh
    exact_mod_cast h
  have h_step_16924 : G.aux_sym_447 ≤ G.B₀ := by exact_mod_cast h_step_16276
  have hrd : ∀ x : 𝓞 L, w.aux_sym_3555 P sc.n x = w.ring_hom_zmod_fld P hP' sc.n x := fun x => by
    simp only [AuxNs1686.aux_sym_3555, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have h_step_31127 : (P : ℕ) ^ sc.n ≤ G.M 0 := h_step_40041.trans (h_step_16924.trans (AuxNs27.aux_le_lem_6155 G _))
    have h_step_23455 := G.aux_lem_26744 (Nat.zero_le G.n)
    have hUc : AuxNs2909 fun o (_ : Fin G.n) => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o) :=
      AuxNs27.aux_lem_12366 ⟨0, aux_sym_1930⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) h_step_23455
    obtain ⟨E, h_step_50981, h_step_42209⟩ := w.alg_hom_zmod_exists_lem_4 hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) h_step_31127
      (fun _ => le_rfl) (fun _ o => zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) hUc
    refine ⟨E, h_step_50981, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have aux_sym_6589 : ∀ o, aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)) = G.aux_sym_7269 α o := fun o => by
      rw [hα]
      exact congrFun (G.aux_eq_lem_1288 (Nat.zero_le G.n)) o
    have hM : (G.aux_sym_447 : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast h_step_16924.trans (AuxNs27.aux_le_lem_6155 G _)
    calc aux_sym_297 (fun o => E (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • G.aux_sym_7269 α o))
        = aux_sym_297 (fun o => E (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • aux_sym_1850 (w.aux_decl_33 1) (zmodDef_268 (w.aux_decl_33 1) (G.M 0) (G.aux_sym_7269 0 o)))) :=
          congrArg aux_sym_297 (funext fun o => by rw [aux_sym_6589 o])
      _ ≤ _ := h_step_42209 α τ'
      _ ≤ sc.τ / 4 := AuxNs27.aux_le_lem_8777 (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.ring_hom_zmod_fld P hP' sc.n := ⟨_, rfl⟩
    have h_step_51551 : ∀ x : 𝓞 L, w.aux_sym_3555 P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, h_step_35869, hpr⟩ := G.aux_le_lem_1849 (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := AuxNs27.aux_lem_2270 h_step_35869 (Fin.succ_injective G.n)
    have aux_sym_9320 := alg_hom_of_ring_hom_zmod_lem (w.fld_1709 P hP') ρ (w.aux_decl_33 1) hU
    obtain ⟨hX, hXZ, aux_sym_5944⟩ := AuxNs27.aux_ne_lem_158 G aux_sym_1930
    have h_step_35146 : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      h_step_40041.trans (h_step_16924.trans (AuxNs27.aux_le_lem_6155 G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), auxDef_10189 (fun ω => ringHomAlgHomZmodDef_2 ρ β.2 (G.aux_sym_7269 ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, aux_sym_1930⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have aux_sym_1266 := congrArg Prod.snd h
      have hb := G.aux_le_lem_1702 (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) aux_sym_1266)
      exact congrArg (ringHomAlgHomZmodDef_2 ρ β.2) hb'
    obtain ⟨E', h_step_44198, h_step_10254, h_step_23858⟩ := zmod_card_le_of_ring_hom_lem aux_sym_5944 h_step_35146 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 ρ)
      (bijective_of_ring_hom_zmod_lem (w.fld_1709 P hP') ρ (w.aux_decl_33 1)) hX hXZ ht
      (E := fun β o => sumDef_37 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 ρ) (E₀ o β.1.succ) β.2) (by convert aux_sym_9320)
    have h_step_11903 : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        aux_sym_297 (fun o => E' (Sum.inl β) o ≠ ringHomAlgHomZmodDef_2 ρ β.2 (G.aux_sym_7269 ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (h_step_10254 β) (le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show sumDef_37 (w.aux_decl_33 1) (ringHomAlgHomZmodDef_2 ρ) (E₀ o β.1.succ) β.2 = ringHomAlgHomZmodDef_2 ρ β.2 (G.aux_sym_7269 ((β.1 : ℕ) + 1) o)
      rw [heq, eq_of_ring_hom_zmod_lem_11]
      simp [AuxNs6046.auxDef_4538]
    have aux_sym_4271 : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast AuxNs27.aux_le_lem_6155 G _
    have htop := AuxNs27.aux_le_lem_7340 (by positivity) aux_sym_4271 (by positivity) hQ hu h_step_16276 hBN hh hF.fld_1346
    refine ⟨fun p o => AuxNs27.auxDef_4092 G.n aux_sym_1930 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine AuxNs27.aux_lem_28310 (h_step_44198.comp (aux_lem_30302 _
        (AuxNs27.aux_surjective_lem_21 G.n aux_sym_1930 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have h_step_37854 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have h_step_23455 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, aux_sym_1930⟩ := Fin.ext h0
        subst hα
        refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 (B := fun o =>
          E' (Sum.inr τ') o ≠ ringHomAlgHomZmodDef_2 ρ τ' (aux_sym_1850 (w.aux_decl_33 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, aux_sym_1930⟩, τ')) o ≠ ringHomAlgHomZmodDef_2 ρ τ' (G.aux_sym_7269 (0 + 1) o) ∨
              G.aux_sym_7269 0 o ≠ aux_sym_1850 (w.aux_decl_33 1) (G.X 0 o) + (G.s : 𝓞 L) * G.aux_sym_7269 (0 + 1) o)) fun o ho => ?_)
          ((aux_sym_4249.aux_sym_1256.AuxNs1721.aux_le_lem_3054
            (le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o h => ⟨τ', h⟩) h_step_23858)
            (aux_sym_4249.aux_sym_1256.AuxNs1721.aux_le_lem_3054 (h_step_11903 (⟨0, aux_sym_1930⟩, τ')) (G.aux_le_lem_6784 aux_sym_1930))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show AuxNs27.auxDef_4092 G.n aux_sym_1930 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, aux_sym_1930⟩, τ') = w.aux_sym_3555 P sc.n (τ' • G.aux_sym_7269 0 o)
        rw [AuxNs27.aux_eq_lem_12903, h1, h2, h_step_51551, h3, ← eq_of_ring_hom_alg_hom_lem_24]
        simp only [map_add, map_mul, map_natCast]
      · have aux_sym_6640 : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, aux_sym_6640⟩, τ')) o ≠
            ringHomAlgHomZmodDef_2 ρ τ' (G.aux_sym_7269 (((⟨(α : ℕ) - 1, aux_sym_6640⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho aux_sym_8036 => ho ?_)
          ((h_step_11903 (⟨(α : ℕ) - 1, aux_sym_6640⟩, τ')).trans (by linarith))
        show AuxNs27.auxDef_4092 G.n aux_sym_1930 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.aux_sym_3555 P sc.n (τ' • G.aux_sym_7269 α o)
        rw [AuxNs27.aux_eq_lem_3770 aux_sym_1930 _ _ α τ' h0, aux_sym_8036, h_step_51551, eq_of_ring_hom_alg_hom_lem_24]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end aux_sym_9833.Field.AuxNs6046.GaloisNumberFieldNs116
