module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.ZMod.ZmodFinsetCard11
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Measure.MeasureGaloisNumberFieldLe357
public import Proofs.Measure.MeasureGaloisNumberFieldLe358
public import Proofs.Measure.MeasureGaloisNumberFieldEq162
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasureZmodNnrealLe14
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldExists24
public import Proofs.ZMod.ZmodFinsetEq2
public import Proofs.Measure.MeasureGaloisNumberField295

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs4125
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem aux_lem_26925 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem of_alg_hom_zmod_lem_7 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : ν → aux_sym_1797 → 𝓞 L} (h : w.algHomZmodDef_5 P n ε E V)
    (hε : ε ≤ ε') : w.algHomZmodDef_5 P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem aux_le_lem_7621 {sc : AuxStruct286} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have aux_sym_5406 : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_43370 _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.aux_sym_3445
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.fld_2523
    have he := sc.aux_sym_2272
    have hT := sc.aux_sym_5686
    have he0 := sc.aux_sym_1729
    have h_step_14050 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) h_step_14050
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_33655 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem of_alg_hom_nnreal_lem_2 {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc β q a) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    w.AuxNs6522 sc (algHomNnrealDef_5 β fun _ : Unit => a) (fun _ => w.algHomDef_175 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.aux_sym_2272
    have hT := sc.aux_sym_5686
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨AuxNs1686.AuxStruct96.aux_sym_181 w J.toAuxStruct96 hX, J.approx X hX, ?_⟩
  refine AuxNs26.AuxNs6603.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : AuxNs2909 (E ((), β)) :=
    @aux_lem_23252 _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have aux_sym_4735 : w.AuxNs4512 P sc.n sc.τ (E ((), β)) (fun o => aux_sym_1850 (w.aux_decl_33 β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.algHomDef_175 1 X o = aux_sym_1850 (w.aux_decl_33 β) (X o) := fun o => (w.eq_of_alg_hom_lem_149 β X o).symm
    simpa only [e] using h2
  have h_step_14909 := w.finset_eq_of_alg_hom_zmod_lem β P sc.n (b := fun _ : Unit => a) (fun _ => J.aux_sym_3831) E hE.1
  change dist _ (w.aux_sym_345.aux_decl_413 P sc.n _ E) ≤ _
  rw [h_step_14909]
  rw [Finset.univ_unique]
  simp only [aux_sym_4518, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, aux_sym_4274]
  exact hP _ aux_sym_4735


theorem alg_hom_of_log_nnreal_lem (sc sc' : AuxStruct286) (h_step_22505 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (h_step_23329 : sc.T ≤ sc'.T) (hc : w.aux_sym_9065 ≤ sc.T) (aux_sym_7719 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_step_4642 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (aux_sym_5417 : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3532 sc M a) {Y : aux_sym_1797 → aux_sym_8728 w.D M} (hY : AuxNs2909 Y) :
    w.AuxNs6522 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.algHomDef_175 1 Y) (w.aux_sym_8035 J Y) := by
  classical
  have aux_sym_1538 : 1 ≤ Fintype.card w.D := by rw [w.finrank_card_eq_lem]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.finrank_card_eq_lem, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have h_step_49552 := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he0 := sc.aux_sym_1729
  have aux_sym_4691 : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.AuxStruct96 sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [h_step_22505, hn']
    exact AuxNs1686.AuxStruct96.mono w (J τ₀).toAuxStruct96 le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using aux_sym_4691
  have aux_sym_2202 : w.aux_sym_8035 J Y = aux_sym_4518 Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [AuxNs1686.aux_sym_8035, hζ]
  rw [aux_sym_2202]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have h_step_37854 : 0 ≤ 50 * w.aux_sym_9065 := by linarith
    have h_step_38969 : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.aux_sym_9065 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 h_step_37854) h_step_38969
      _ = 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have aux_sym_7472 : w.AuxStruct101 sc'.ω := by rw [h_step_22505]; exact (J 1).aux_sym_1790
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).aux_sym_3831
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact AuxNs1686.of_exp_log_lem_4 w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard aux_sym_1538 (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ aux_sym_7472 he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.algHomDef_175 1 Y) (fun _ _ => rfl) he0 h_step_4642 aux_sym_7719 (by linarith) aux_sym_5417 hN' hG

end aux_sym_9833.Field.AuxNs305.AuxNs4125

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs1686.dist_le_of_alg_hom_nnreal_lem (sc : AuxStruct286) (hc : w.aux_sym_9065 ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {aux_sym_3147 v' q : ℕ} [NeZero aux_sym_3147] [NeZero v'] [NeZero q] (hq : q = aux_sym_3147 * v')
    (JB : w.AuxNs3805 sc β q b) (h_step_9553 : w.AuxNs3805 sc β aux_sym_3147 b) (X : aux_sym_1797 → aux_sym_8728 w.D q) (hX : AuxNs2909 X) :
    dist (JB.Y X ⊞₂ aux_sym_9505 w.W (fun o => auxDef_9061 aux_sym_3147 v' (X o)))
      (h_step_9553.Y (fun o => zmodDef_18 aux_sym_3147 (X o)) ⊞₂ aux_sym_9505 w.W (fun o => auxDef_9061 aux_sym_3147 v' (X o))) ≤ 50 * sc.e := by
  classical
  have aux_sym_1386 : aux_sym_3147 = 1 * aux_sym_3147 * 1 := by ring
  obtain ⟨aux_sym_8976, htop, hind⟩ :=
    aux_sym_3104.1 (aux_lem_26697 (m0 := 1) (M := aux_sym_3147) (v₁ := 1) aux_sym_1386 hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.finrank_card_eq_lem]; exact Module.finrank_pos
  have hx := AuxNs4125.of_alg_hom_nnreal_lem_2 w h_step_9553 aux_sym_8976
  have hx' := AuxNs4125.of_alg_hom_nnreal_lem_2 w JB hX
  refine w.dist_le_of_alg_hom_zmod_lem_2 JB.aux_sym_1790 hc (ν := Unit) (a := algHomNnrealDef_5 β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (aux_sym_3147 : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold algHomNnrealDef_5
    split_ifs
    · exact JB.aux_sym_3831
    · exact AuxNs4125.aux_lem_26925 _
  · intro i k μ
    unfold algHomNnrealDef_5
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h_step_290 : (1 : ℝ) ≤ aux_sym_3147 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne aux_sym_3147)
    have aux_sym_10642 : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have aux_sym_6589 : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log aux_sym_10642 aux_sym_6589
    have hlq := JB.log_fld_15
    have h_step_41943 := sc.aux_sym_10381
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.algHomDef_175 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.algHomDef_175 1 (fun o => zmodDef_18 aux_sym_3147 (X o)) t +
        (aux_sym_3147 : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (auxDef_9061 aux_sym_3147 v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact AuxNs4125.aux_eq_lem_3493 hq (w.aux_decl_33 1) (X t)
    have hτ := sc.aux_sym_3445
    have hp : aux_sym_297 (fun t => w.algHomDef_175 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.algHomDef_175 1 (fun o => zmodDef_18 aux_sym_3147 (X o)) t +
        (aux_sym_3147 : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (auxDef_9061 aux_sym_3147 v' (X t))) = 0 := by
      simp only [aux_sym_297, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, h_step_8840⟩ := AuxNs4125.aux_le_lem_7621 hP (q := aux_sym_3147) hd h_step_9553.hat
    obtain ⟨E, hE, hI⟩ := AuxNs4125.alg_hom_zmod_exists_lem_3 w (JB.aux_sym_1790 hP) sc.n h_step_8840 aux_sym_8976 htop.1 hind
    exact ⟨E, AuxNs4125.of_alg_hom_zmod_lem_7 w hE hr, hI⟩

theorem AuxNs1686.alg_hom_of_log_card_lem_2 (sc sc₁ sc' : AuxStruct286) (g : aux_sym_6503) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.aux_sym_9065 ≤ sc.T) (h_step_23329 : sc.T ≤ sc'.T) (h_step_22505 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_step_50089 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (aux_sym_7719 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_step_4642 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (aux_sym_5417 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (aux_sym_8806 : AuxStruct14 g Lp) (iA aux_sym_6470 : ℕ) (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K) {aux_sym_3147 : ℕ} [NeZero aux_sym_3147]
    (aux_sym_903 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * aux_sym_3147)
    (aux_sym_4873 : w.AuxNs3805 sc₁ 1 aux_sym_3147 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) (h_step_9553 : w.AuxNs3805 sc σ aux_sym_3147 (aux_sym_8806.nnrealFinsetIndicatorDef iA))
    (Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_3147) (h_step_21911 : AuxNs2909 Y) :
    w.AuxNs6522 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831)
      (fun _ => w.algHomDef_175 1 Y) (aux_sym_4873.Y Y ⊞₂ h_step_9553.Y Y) := by
  exact AuxNs4125.alg_hom_of_log_card_lem w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_step_23329 h_step_22505 hn' h_step_50089 hY' hτ' aux_sym_7719 h_step_4642
    hG' aux_sym_5417 σ aux_sym_8806 iA aux_sym_6470 h_step_2835 htA aux_sym_903 aux_sym_4873 h_step_9553 Y h_step_21911

theorem AuxNs1686.dist_le_of_alg_hom_log_lem (sc sc₁ sc' : AuxStruct286) (g : aux_sym_6503) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.aux_sym_9065 ≤ sc.T) (h_step_23329 : sc.T ≤ sc'.T) (h_step_22505 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (h_step_50089 : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (aux_sym_7719 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_step_4642 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (aux_sym_5417 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (aux_sym_8806 : AuxStruct14 g Lp) (iA aux_sym_6470 : ℕ) (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K)
    {m0 M v₁ v' aux_sym_3147 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero aux_sym_3147] [NeZero q]
    (hA : aux_sym_3147 = m0 * M * v₁) (hq : q = aux_sym_3147 * v') (hm0 : (m0 : ℝ) ≤ w.aux_sym_9065) (hclo : w.aux_sym_9065 < sc.lo)
    (aux_sym_903 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (aux_sym_4873 : w.AuxNs3805 sc₁ 1 aux_sym_3147 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) (h_step_9553 : w.AuxNs3805 sc σ aux_sym_3147 (aux_sym_8806.nnrealFinsetIndicatorDef iA))
    (J : w.AuxNs3532 sc M (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) τ').aux_sym_3831))
    (X : aux_sym_1797 → aux_sym_8728 w.D q) (hX : AuxNs2909 X) :
    dist ((aux_sym_4873.Y (fun o => zmodDef_18 aux_sym_3147 (X o)) ⊞₂ h_step_9553.Y (fun o => zmodDef_18 aux_sym_3147 (X o))) ⊞₂
        aux_sym_9505 w.W (fun o => zmodDef_25 m0 M v₁ aux_sym_3147 (X o)))
      (w.aux_sym_8035 J (fun o => zmodDef_208 m0 M (X o)) ⊞₂ aux_sym_9505 w.W (fun o => zmodDef_25 m0 M v₁ aux_sym_3147 (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, h_step_26491, hind⟩ := aux_sym_3104.1 (aux_lem_22991 hA hq hX)
  obtain ⟨aux_sym_8976, -, -⟩ := aux_sym_3104.1 (aux_lem_26697 hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.finrank_card_eq_lem]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have h_step_51421 : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have h_step_32909 : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have h_step_42496 := sc'.aux_sym_3445
  have hMq : (M : ℝ) ≤ aux_sym_3147 := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le h_step_51421 h_step_32909
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have h_step_31416 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * aux_sym_3147 :=
    aux_sym_903.trans (mul_le_mul_of_nonneg_left hMq h_step_42496.le)
  have hx := AuxNs4125.alg_hom_of_log_nnreal_lem w sc sc' h_step_22505 hn' hτ' h_step_23329 hc aux_sym_7719 h_step_4642 hG' aux_sym_5417 J hmid
  have hx' := w.alg_hom_of_log_card_lem_2 sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc h_step_23329 h_step_22505 hn' h_step_50089 hY' hτ' aux_sym_7719 h_step_4642 hG' aux_sym_5417
    σ aux_sym_8806 iA aux_sym_6470 h_step_2835 htA h_step_31416 aux_sym_4873 h_step_9553 (fun o => zmodDef_18 aux_sym_3147 (X o)) aux_sym_8976
  have h_step_3034 : w.AuxStruct101 sc'.ω := by rw [h_step_22505, ← hω]; exact aux_sym_4873.aux_sym_1790
  have h_step_14040 : w.aux_sym_9065 ≤ sc'.T := hc.trans h_step_23329
  refine w.dist_le_of_alg_hom_zmod_lem_2 h_step_3034 h_step_14040 (ν := Unit)
    (a := fun i => (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' h_step_26491.1 h_step_26491 ?_ (fun _ c => sumDef_229 (w.aux_decl_33 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [h_step_50089]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).aux_sym_3831
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ aux_sym_3147 := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log aux_sym_3147 := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := aux_sym_4873.log_fld_15
    rw [hT] at hlq
    have h_step_41943 := sc'.aux_sym_10381
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.algHomDef_175 1 (fun o => zmodDef_18 aux_sym_3147 (X o)) t ≠ (m0 : 𝓞 L) * w.algHomDef_175 1 (fun o => zmodDef_208 m0 M (X o)) t +
        sumDef_229 (w.aux_decl_33 1) m0 M (zmodDef_25 m0 M v₁ aux_sym_3147 (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact aux_eq_lem_10480 hA hq (w.aux_decl_33 1) (X t)
    have hp : aux_sym_297 (fun t => w.algHomDef_175 1 (fun o => zmodDef_18 aux_sym_3147 (X o)) t ≠ (m0 : 𝓞 L) *
        w.algHomDef_175 1 (fun o => zmodDef_208 m0 M (X o)) t + sumDef_229 (w.aux_decl_33 1) m0 M (zmodDef_25 m0 M v₁ aux_sym_3147 (X t))) = 0 := by
      simp only [aux_sym_297, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have h_step_9610 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact aux_sym_903
    obtain ⟨hr, h_step_8840⟩ := AuxNs4125.aux_le_lem_7621 hP (q := M) hd h_step_9610
    obtain ⟨E, hE, hI⟩ := AuxNs4125.alg_hom_zmod_exists_lem_3 w (h_step_3034 hP) sc'.n h_step_8840 hmid h_step_26491.1 hind
    exact ⟨E, AuxNs4125.of_alg_hom_zmod_lem_7 w hE hr, hI⟩

end aux_sym_9833.Field.AuxNs305
