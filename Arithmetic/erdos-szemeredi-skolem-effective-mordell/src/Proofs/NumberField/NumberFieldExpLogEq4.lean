module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.ExpLogFinsetLe9
public import Proofs.NumberField.NumberFieldFinset6
public import Proofs.Finset.FinsetSumEq10
public import Proofs.NumberField.NumberFieldFinset5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldExpNs
open Finset Real NumberField IsDedekindDomain AuxNs6555 NumberFieldFinsetNs7
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma aux_eq_lem_1854 (μ : aux_sym_4778 Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.aux_sym_6188 (fun ω => f (X ω)) = μ.aux_sym_6188 X := by
  unfold aux_sym_4778.aux_sym_6188
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [aux_sym_4778.aux_sym_10912, hf.eq_iff]

private lemma aux_eq_lem_1209 (μ : aux_sym_4778 Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.auxDef_13926 (fun ω => (Z ω, X ω)) Y = μ.auxDef_13926 (fun ω => (X ω, Z ω)) Y := by
  unfold aux_sym_4778.auxDef_13926
  congr 1
  have h := aux_eq_lem_1854 μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma aux_le_lem_7214 (hE : logDef_2) (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.auxDef_4843 (fun ω => (W ω, Y ω)) X) : μ.auxDef_13926 X W ≤ μ.auxDef_13926 Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := aux_eq_lem_1209 μ X Y W
  linarith

private lemma aux_le_lem_9548 (hE : logDef_2) (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (aux_sym_5944 : μ.auxDef_4843 (fun ω => (Y ω, X ω)) Z)
    (hY : μ.auxDef_4843 (fun ω => (Y ω, Z ω)) Y') : μ.auxDef_13926 X Y - μ.auxDef_13926 X Y' ≤ μ.auxDef_13926 Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 aux_sym_5944
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := aux_eq_lem_1209 μ X Z Y
  linarith

private lemma aux_le_lem_1017 (hE : logDef_2) (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.auxDef_4843 Y' (fun ω => (Y ω, Z ω))) :
    μ.auxDef_13926 Z Y - μ.auxDef_13926 Z (fun ω => (Y ω, X ω)) ≤ μ.auxDef_13926 X Y - μ.auxDef_13926 X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := aux_eq_lem_1209 μ X Z Y
  linarith

private lemma of_finset_lem_257 (s : Finset Ω) (hs : s.Nonempty) : (aux_sym_4778.aux_sym_250 s).sumDef_69 := by
  refine ⟨fun _ => by simp [aux_sym_4778.aux_sym_250], ?_⟩
  simp only [aux_sym_4778.aux_sym_250, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def logDef_12 (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma aux_iff_lem_1639 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    auxDef_1106 q k x = auxDef_1106 q k y ↔ x - y ∈ auxDef_11150 q k := by
  constructor
  · intro h
    have hx : x ∈ auxDef_1106 q k x := by simp [auxDef_1106]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [auxDef_1106, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (auxDef_11150 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (auxDef_11150 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

private lemma le_of_finset_lem_3 (hE : logDef_2) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_step_30890 : (0 : K) ∉ C) (hst : σ.auxDef_8551 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (aux_sym_9897 : σ.auxDef_8833 B C q Δ m K₁ κ₁) :
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ logDef_12 K₁ + 2 * logDef_12 K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_step_16422, h_step_10973, h_step_34690, h_step_10735, h_step_18183⟩ := hV
  obtain ⟨hΔ, hm, aux_sym_4200, -⟩ := aux_sym_9897
  have hμ : (σ.aux_decl_3 B C).sumDef_69 := of_finset_lem_257 _ (h_step_10973.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.aux_decl_3 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, Finset.mem_product] using hω
  let h_step_48474 : K × K → ℤ × Set K := fun p =>
    (aux_sym_217 q m Δ p.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ aux_sym_217 q m Δ c = aux_sym_217 q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ h_step_48474 p = h_step_48474 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : AuxNs343 K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : AuxNs343 K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have aux_sym_5794 : AuxNs343.AuxNs91 P A C τ₁ := by
    refine ⟨h_step_16422, h_step_10973, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨h_step_34690 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_step_53620
      refine ⟨h_step_10735 a ha a' ha' c hc c' hc' hz h_step_53620.1, ?_⟩
      show (aux_sym_217 q m Δ c, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ c) (a * c)) =
        (aux_sym_217 q m Δ c', auxDef_1106 q (σ.n q + aux_sym_217 q m Δ c') (a' * c'))
      rw [h_step_53620.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨h_step_18183 a ha a' ha' c hc h, ?_⟩
      show (aux_sym_217 q m Δ c, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ c) (a * c)) =
        (aux_sym_217 q m Δ c, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_step_30890 (h0 ▸ hc)
      have h2 := (iff_of_finset_lem_59 q σ.n a a' hq).1 (congrFun h q)
      have := aux_mem_lem_1067 q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((aux_iff_lem_1639 _ _ _ _).2 ?_)
      exact aux_le_lem_5796 q (by linarith [aux_le_lem_656 q m hΔ c]) this
  have aux_sym_5024 : AuxNs343.AuxNs57 P A C σ τ₁ τ₂ := by
    refine ⟨aux_sym_5794, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast h_step_10973.card_pos.ne'
  have h_step_47938 : ∀ f : AuxNs343 K → ℝ, AuxNs343.aux_sym_181 σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have h_step_43605 := hnc τ₁ τ₂
  unfold AuxNs343.auxDef_2616 at h_step_43605
  rw [h_step_47938, h_step_47938] at h_step_43605
  set μ := σ.aux_decl_3 B C with h_step_44800
  have h_step_29544 : μ.auxDef_13926 (fun ω => aux_sym_217 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ logDef_12 K₁ := by
    set J : K × K × K → ℤ := fun ω => (aux_sym_61 q ω.2.2 - m ω.2.2) / aux_sym_4326 Δ with aux_sym_5952
    have hd := aux_lt_lem_392 hΔ
    have h1 : μ.auxDef_13926 (fun ω => aux_sym_217 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.auxDef_13926 J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine aux_le_lem_7214 hE μ hμ _ _ _ fun ω hω ω' h_step_22505 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have aux_sym_2239 : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' h_step_22505).2.2 (Quotient.exact h1)
      show m ω.2.2 + aux_sym_4326 Δ * J ω = m ω'.2.2 + aux_sym_4326 Δ * J ω'
      rw [aux_sym_2239, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := ExpLogNs33.aux_le_lem_7593 μ J hμ
    have aux_sym_2202 : ∀ ω, |(J ω : ℝ)| ≤ |(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2| / aux_sym_4326 Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (aux_sym_61 q ω.2.2 - m ω.2.2) (aux_sym_4326 Δ)
      have e2 := Int.emod_nonneg (aux_sym_61 q ω.2.2 - m ω.2.2) hd.ne'
      have aux_sym_7858 := Int.emod_lt_of_pos (aux_sym_61 q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < aux_sym_4326 Δ := by exact_mod_cast hd
      have key : (aux_sym_4326 Δ : ℝ) * |(J ω : ℝ)| ≤ |(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2| + aux_sym_4326 Δ := by
        have h_step_44587 : (aux_sym_4326 Δ : ℝ) * (J ω : ℝ) + ((aux_sym_61 q ω.2.2 - m ω.2.2) % aux_sym_4326 Δ : ℤ) =
            (aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have h_step_21217 : (0 : ℝ) ≤ ((aux_sym_61 q ω.2.2 - m ω.2.2) % aux_sym_4326 Δ : ℤ) := by exact_mod_cast e2
        have h_step_25258 : (((aux_sym_61 q ω.2.2 - m ω.2.2) % aux_sym_4326 Δ : ℤ) : ℝ) < aux_sym_4326 Δ := by exact_mod_cast aux_sym_7858
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (aux_sym_4326 Δ : ℝ) * (J ω : ℝ) = ((aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2) -
            ((aux_sym_61 q ω.2.2 - m ω.2.2) % aux_sym_4326 Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h_step_21217]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have h_step_52890 : μ.sumDef_7 (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < aux_sym_4326 Δ := by exact_mod_cast hd
      have h_step_37123 : (Δ : ℝ) ≤ 3 * aux_sym_4326 Δ := by
        have : (Δ : ℤ) ≤ 3 * aux_sym_4326 Δ := by unfold aux_sym_4326; omega
        exact_mod_cast this
      have hle : μ.sumDef_7 (fun ω => |(J ω : ℝ)|) ≤
          μ.sumDef_7 (fun ω => |(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2|) / aux_sym_4326 Δ + 1 := by
        unfold aux_sym_4778.sumDef_7
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2| / aux_sym_4326 Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (aux_sym_2202 ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2|) / aux_sym_4326 Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.sumDef_7 (fun ω => |(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2|) / aux_sym_4326 Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have h_step_4308 : 0 ≤ μ.sumDef_7 (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.sumDef_7 fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold logDef_12
    linarith
  have h_step_7159 : σ.aux_sym_7170 P B C - τ₁.aux_sym_7170 P B C ≤ logDef_12 K₁ := by
    have aux_sym_2961 : σ.aux_sym_7170 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have aux_sym_7560 : τ₁.aux_sym_7170 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := aux_le_lem_9548 hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => aux_sym_217 q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show aux_sym_217 q m Δ ω.2.2 = aux_sym_217 q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_step_11541, h12⟩ := Prod.mk.inj h1
        obtain ⟨h_step_29939, h_step_10748⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact h_step_10748, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [h_step_11541, h_step_29939, Quotient.sound (s := mu') hr])
    have aux_sym_3181 := (hE μ (fun ω => aux_sym_217 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h_step_11716⟩ := Prod.mk.inj h2
        exact h_step_11716)
    rw [aux_sym_2961, aux_sym_7560]
    linarith
  have h_step_9445 : μ.auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logDef_12 K₁ ≤ σ.aux_sym_3103 P B C - τ₁.aux_sym_3103 P B C := by
    have hp1 : σ.aux_sym_3103 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        μ.auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.aux_sym_3103 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        μ.auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have aux_sym_10718 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have aux_sym_1654 := aux_le_lem_1017 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (aux_sym_217 q m Δ ω.2.2,
        auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have aux_sym_4352 : h_step_48474 (ω.1, ω.2.2) = h_step_48474 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), h_step_48474 (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), h_step_48474 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, aux_sym_4352])
    have aux_sym_4651 : μ.auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.auxDef_13926 (fun ω => aux_sym_217 q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      aux_le_lem_7214 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : aux_sym_217 q m Δ ω.2.2 = aux_sym_217 q m Δ ω'.2.2 := h2
        have h_step_38535 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (aux_sym_217 q m Δ ω'.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', h_step_38535]
    have aux_sym_421 := (hE μ (fun ω => aux_sym_217 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' h_step_22505 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (h_step_34690 _ (hsupp ω hω).1 _ (hsupp ω' h_step_22505).1 _ (hsupp ω hω).2.2 _ (hsupp ω' h_step_22505).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ logDef_12 K₁ := by
    unfold logDef_12
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have h_step_23369 : 0 ≤ logDef_12 K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.aux_sym_3103 P B C < σ.aux_sym_3103 P B C
  · have hc : ¬ (σ.aux_sym_7170 P B C - τ₁.aux_sym_7170 P B C ≤ ε * (σ.aux_sym_3103 P B C - τ₁.aux_sym_3103 P B C)) :=
      fun h => h_step_43605 ⟨aux_sym_5024, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left h_step_9445 hε.le
    have h2 : μ.auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logDef_12 K₁ < logDef_12 K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * logDef_12 K₁ / ε = 2 * (logDef_12 K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * logDef_12 K₁ / ε = 2 * (logDef_12 K₁ / ε) := by ring
    linarith

def auxDef_10256 (ε K₁ : ℝ) : ℝ := logDef_12 K₁ + 2 * logDef_12 K₁ / ε

def expDef_10 (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * auxDef_10256 ε K₁ / κ₁)

section AuxNs6246
variable {Ω γ : Type}

private lemma aux_eq_lem_10941 (μ : aux_sym_4778 Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.aux_decl_2 W).aux_sym_10912 (fun x => E x.swap) = (μ.aux_decl_2 W).aux_sym_10912 E := by
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_2
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]

private lemma aux_lem_10114 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (W : Ω → γ) : (μ.aux_decl_2 W).sumDef_69 := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold aux_sym_4778.aux_decl_2
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := FinsetSumNs2.aux_eq_lem_10979 μ W hμ (fun _ => True)
    simp only [aux_sym_4778.aux_sym_10912] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]

private lemma aux_le_lem_3299 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E F : Ω → Prop) :
    μ.aux_sym_10912 (fun ω => E ω ∨ F ω) ≤ μ.aux_sym_10912 E + μ.aux_sym_10912 F := by
  simp only [aux_sym_4778.aux_sym_10912, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all

end AuxNs6246

theorem le_of_finset_lem_85 (hE : logDef_2) (hC' : expDef_30) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_step_30890 : (0 : K) ∉ C) (hst : σ.auxDef_8551 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (aux_sym_9897 : σ.auxDef_8833 B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, expDef_10 ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => auxDef_1106 q (σ.n q + lift Δ) a = x₀ (aux_sym_269 P σ.n a)) := by
  have hK₃ := le_of_finset_lem_3 hE hε hK₁ hB hC h_step_30890 hst hq aux_sym_9897
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, h_step_10973, -, h_step_10735, h_step_18183⟩ := hV
  obtain ⟨hΔ, -, -, h_step_42744⟩ := aux_sym_9897
  set μ := σ.aux_decl_3 B C with h_step_44800
  have hμ : μ.sumDef_69 := of_finset_lem_257 _ (h_step_10973.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [h_step_44800, AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, Finset.mem_product] using hω
  set ν := μ.aux_decl_2 σ.aux_sym_4220 with h_step_7405
  have hν : ν.sumDef_69 := aux_lem_10114 μ hμ σ.aux_sym_4220
  have h_step_14175 : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.aux_sym_4220 x.1 = σ.aux_sym_4220 x.2 := fun x hx => by
    simp only [h_step_7405, aux_sym_4778.aux_decl_2, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set aux_sym_3548 : K × K × K → ℤ × Set K := fun ω =>
    (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)) with h_step_16102
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (aux_sym_269 P σ.n x.1.1, x.1.2.2) with hV
  have h_step_1308 : ν.auxDef_13926 (fun x => aux_sym_3548 x.2) V ≤ auxDef_10256 ε K₁ := by
    have h1 : ν.auxDef_13926 (fun x => aux_sym_3548 x.2) V ≤ ν.auxDef_13926 (fun x => aux_sym_3548 x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => aux_sym_3548 x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := h_step_14175 x hx
        obtain ⟨hy1, hy2, hyw⟩ := h_step_14175 y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq, Quotient.eq] at hxw
          exact h_step_10735 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have aux_sym_10730 : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq, Quotient.eq] at hyw
          exact h_step_10735 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact h_step_18183 _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy aux_sym_10730)))
    have h2 : ν.auxDef_13926 (fun x => aux_sym_3548 x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.auxDef_13926 aux_sym_3548 (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      FinsetSumNs2.aux_eq_lem_4977 ν μ _ _ _ _ fun E =>
        FinsetSumNs2.aux_eq_lem_7922 μ σ.aux_sym_4220 hμ (fun ω => E (aux_sym_3548 ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set aux_sym_10825 : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ aux_sym_61 q x.2.2.2 - aux_sym_61 q x.1.2.2 with aux_sym_4939
  have aux_sym_4939 : κ₁ / 2 ≤ ν.aux_sym_10912 aux_sym_10825 := by
    have h1 : ν.aux_sym_10912 (fun p => (Δ : ℤ) ≤ |aux_sym_61 q p.1.2.2 - aux_sym_61 q p.2.2.2|) ≤
        ν.aux_sym_10912 (fun x => aux_sym_10825 x.swap) + ν.aux_sym_10912 aux_sym_10825 := by
      refine le_trans (NumberFieldFinsetNs4.aux_le_lem_139 ν hν.1 fun x _ hx => ?_) (aux_le_lem_3299 ν hν _ _)
      show (Δ : ℤ) ≤ aux_sym_61 q x.1.2.2 - aux_sym_61 q x.2.2.2 ∨ (Δ : ℤ) ≤ aux_sym_61 q x.2.2.2 - aux_sym_61 q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [aux_eq_lem_10941] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => aux_sym_3548 x.2) V aux_sym_10825 (auxDef_10256 ε K₁) (κ₁ / 2) hν (by positivity) h_step_1308 aux_sym_4939
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    auxDef_1106 q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have h_step_31253 : ∀ x ∈ ν.supp, aux_sym_10825 x → aux_sym_3548 x.2 = τ (V x) →
      auxDef_1106 q (σ.n q + lift Δ) x.1.1 = x₀' (aux_sym_269 P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := h_step_14175 x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_step_30890 (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [AuxNs343.aux_sym_4220, Prod.mk.injEq] at hxw
      exact hxw.1
    have h_step_28715 : (τ (V x)).2 = auxDef_1106 q (σ.n q + aux_sym_217 q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have aux_sym_8036 : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [h_step_28715]; simp [auxDef_1106]⟩
    have hs := Classical.epsilon_spec aux_sym_8036
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with h_step_2211
    rw [h_step_28715] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ auxDef_11150 q (σ.n q + aux_sym_217 q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := aux_mem_lem_1067 q hs' (inv_ne_zero hc0)
    rw [aux_eq_lem_15486] at hm1
    have hlv := aux_lt_lem_303 q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ auxDef_11150 q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine aux_le_lem_5796 q ?_ hm1
      have hg' : (Δ : ℤ) ≤ aux_sym_61 q x.2.2.2 - aux_sym_61 q x.1.2.2 := hg
      unfold lift
      omega
    show auxDef_1106 q (σ.n q + lift Δ) x.1.1 = auxDef_1106 q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [aux_iff_lem_1639]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have h_step_29987 : expDef_10 ε κ₁ K₁ ≤
      μ.aux_sym_10912 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.1 = x₀' (aux_sym_269 P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * auxDef_10256 ε K₁ / (κ₁ / 2)) = expDef_10 ε κ₁ K₁ := by
      unfold expDef_10
      rw [show -2 * auxDef_10256 ε K₁ / (κ₁ / 2) = -4 * auxDef_10256 ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← FinsetSumNs2.aux_eq_lem_10979 μ σ.aux_sym_4220 hμ]
    exact hτ.trans (NumberFieldFinsetNs4.aux_le_lem_139 ν hν.1 fun x hx h => h_step_31253 x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => auxDef_1106 q (σ.n q + lift Δ) a = x₀' (aux_sym_269 P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have h_step_40890 : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      auxDef_1106 q (σ.n q + lift Δ) ω.1 = x₀' (aux_sym_269 P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if auxDef_1106 q (σ.n q + lift Δ) a = x₀' (aux_sym_269 P σ.n a, c) then 1 else 0) =
        #B * ∑ c ∈ C, if auxDef_1106 q (σ.n q + lift Δ) a = x₀' (aux_sym_269 P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have h_step_16837 : μ.aux_sym_10912 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.1 = x₀' (aux_sym_269 P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [h_step_44800, AuxNs343.aux_decl_3, FinsetSumNs2.eq_of_finset_lem_306, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) h_step_40890 using 2
    · ring_nf
    · push_cast; ring_nf
  have h_step_16873 : (0 : ℝ) < #σ.A' := by exact_mod_cast h_step_10973.card_pos
  have h_step_21567 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_step_35666 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := h_step_29987.trans (le_of_eq h_step_16837)
  rw [le_div_iff₀ (by positivity)] at h1
  have h_step_33349 : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show expDef_10 ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : expDef_10 ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end AuxNs3019.AuxNs6261.NumberFieldExpNs
