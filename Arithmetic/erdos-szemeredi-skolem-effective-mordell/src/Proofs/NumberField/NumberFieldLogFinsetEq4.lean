module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldValuationFinsetEqZero
public import Proofs.Finset.ExpLogFinsetLe9
public import Proofs.NumberField.NumberFieldFinset6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldLogNs2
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

theorem le_of_finset_lem_9 (hE : logDef_2) {ε κ K₁ aux_sym_2985 : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : AuxNs343 K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_step_30890 : (0 : K) ∉ C) (hst : σ.auxDef_8551 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (aux_sym_9897 : σ.auxDef_8833 B C q Δ m K₁ κ₁)
    (hy : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) ≤ aux_sym_2985) :
    (σ.aux_decl_3 B C).auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ logDef_12 K₁ + (logDef_12 K₁ + aux_sym_2985) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_step_16422, h_step_10973, h_step_34690, h_step_10735, h_step_18183⟩ := hV
  obtain ⟨hΔ, hm, aux_sym_4200, -⟩ := aux_sym_9897
  have hμ : (σ.aux_decl_3 B C).sumDef_69 := of_finset_lem_257 _ (h_step_10973.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.aux_decl_3 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, aux_sym_4326]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have h_step_16516 : ∀ x q', q' ≠ q → aux_sym_269 P n' x q' = aux_sym_269 P σ.n x q' := by
    intro x q' aux_sym_8036
    simp only [aux_sym_269, hn', Function.update_of_ne aux_sym_8036]
  have h_step_38828 : ∀ x, aux_sym_269 P n' x q = auxDef_1106 q (σ.n q + lift Δ) x := by
    intro x
    rw [eq_of_finset_lem_441 q n' x hq]
    simp [hn', auxDef_1106]
  have h_step_12445 : ∀ a a', aux_sym_269 P n' a = aux_sym_269 P n' a' →
      aux_sym_269 P σ.n a = aux_sym_269 P σ.n a' ∧ a - a' ∈ auxDef_11150 q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ auxDef_11150 q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [h_step_38828, h_step_38828, aux_iff_lem_1639] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases aux_sym_8036 : q' = q
    · subst aux_sym_8036
      rw [iff_of_finset_lem_59 q' σ.n a a' hq]
      exact aux_le_lem_5796 q' (by omega) hq'
    · rw [← h_step_16516 a q' aux_sym_8036, ← h_step_16516 a' q' aux_sym_8036, h]
  have h_step_21352 : ∀ a a', aux_sym_269 P σ.n a = aux_sym_269 P σ.n a' →
      auxDef_1106 q (σ.n q + lift Δ) a = auxDef_1106 q (σ.n q + lift Δ) a' → aux_sym_269 P n' a = aux_sym_269 P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases aux_sym_8036 : q' = q
    · subst aux_sym_8036
      rw [h_step_38828, h_step_38828, h2]
    · rw [h_step_16516 a q' aux_sym_8036, h_step_16516 a' q' aux_sym_8036, h1]
  let h_step_48474 : K × K → ℤ × Set K := fun p =>
    (aux_sym_217 q m Δ p.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ aux_sym_217 q m Δ c = aux_sym_217 q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ h_step_48474 p = h_step_48474 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : AuxNs343 K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : AuxNs343 K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have aux_sym_5794 : AuxNs343.AuxNs91 P A C τ₁ := by
    refine ⟨h_step_16422, h_step_10973, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨h_step_34690 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_step_53620
      refine ⟨h_step_10735 a ha a' ha' c hc c' hc' hz h_step_53620.1, ?_⟩
      show (aux_sym_217 q m Δ c, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ c) (a * c)) =
        (aux_sym_217 q m Δ c', auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ c') (a' * c'))
      rw [h_step_53620.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := h_step_12445 a a' h
      refine ⟨h_step_18183 a ha a' ha' c hc h1, ?_⟩
      show (aux_sym_217 q m Δ c, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ c) (a * c)) =
        (aux_sym_217 q m Δ c, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_step_30890 (h0 ▸ hc)
      have := aux_mem_lem_1067 q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((aux_iff_lem_1639 _ _ _ _).2 ?_)
      exact aux_le_lem_5796 q (by linarith [aux_le_lem_656 q m hΔ c]) this
  have aux_sym_5024 : AuxNs343.AuxNs57 P A C σ τ₁ τ₂ := by
    refine ⟨aux_sym_5794, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases aux_sym_8036 : q' = q
      · subst aux_sym_8036
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne aux_sym_8036]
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
  have h_step_7159 : σ.aux_sym_7170 P B C - τ₁.aux_sym_7170 P B C ≤ aux_sym_2985 + logDef_12 K₁ := by
    have aux_sym_2961 : σ.aux_sym_7170 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have aux_sym_7560 : τ₁.aux_sym_7170 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P n' ω.1)) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := aux_le_lem_9548 hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, aux_sym_269 P n' ω.1)) (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show auxDef_1106 q _ ω.1 = auxDef_1106 q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_step_11541, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, aux_sym_269 P n' ω.1) = (ω'.1 + ω'.2.1, aux_sym_269 P n' ω'.1)
        rw [h_step_11541, h_step_21352 _ _ h12 h2])
    have aux_sym_3004 : μ.auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) ≤
        μ.auxDef_13926 (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) :=
      aux_le_lem_7214 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_step_11541, -⟩ := Prod.mk.inj h1
        show auxDef_1106 q _ ω.1 = auxDef_1106 q _ ω'.1
        have h2' : auxDef_1106 q (σ.n q + lift Δ) ω.2.1 = auxDef_1106 q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [aux_iff_lem_1639] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination h_step_11541
        rw [e]
        exact neg_mem h2'
    have aux_sym_2445 := (hE μ (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨h_step_11541, h12⟩ := Prod.mk.inj h
        show aux_sym_269 P σ.n ω.2.1 = aux_sym_269 P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [iff_of_finset_lem_59 q' σ.n _ _ hq']
          have := (iff_of_finset_lem_59 q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination h_step_11541
          rw [e]
          exact neg_mem this
        · simp [aux_sym_269, hq'])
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
  have h_step_9445 : μ.auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logDef_12 K₁ ≤
      σ.aux_sym_3103 P B C - τ₁.aux_sym_3103 P B C := by
    have hp1 : σ.aux_sym_3103 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) +
        μ.auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.aux_sym_3103 P B C = μ.auxDef_13926 (fun ω => ω.1) (fun ω => aux_sym_269 P n' ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.1) (fun ω => aux_sym_269 P n' ω.2.1) +
        μ.auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1) (fun ω => aux_sym_269 P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (h_step_12445 _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) (fun ω => aux_sym_269 P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (h_step_12445 _ _ h).1)
    have aux_sym_10718 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have aux_sym_1654 := aux_le_lem_1017 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have aux_sym_4352 : h_step_48474 (ω.1, ω.2.2) = h_step_48474 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), h_step_48474 (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), h_step_48474 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, aux_sym_4352])
    have aux_sym_4651 : μ.auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.auxDef_13926 (fun ω => aux_sym_217 q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      aux_le_lem_7214 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : aux_sym_217 q m Δ ω.2.2 = aux_sym_217 q m Δ ω'.2.2 := h2
        have h_step_38535 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (aux_sym_217 q m Δ ω'.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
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
  have h_step_53928 : 0 ≤ aux_sym_2985 :=
    le_trans (hE μ (fun ω => auxDef_1106 q (σ.n q + lift Δ) ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.aux_sym_3103 P B C < σ.aux_sym_3103 P B C
  · have hc : ¬ (σ.aux_sym_7170 P B C - τ₁.aux_sym_7170 P B C ≤ ε * (σ.aux_sym_3103 P B C - τ₁.aux_sym_3103 P B C)) :=
      fun h => h_step_43605 ⟨aux_sym_5024, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left h_step_9445 hε.le
    have h2 : μ.auxDef_13926 (fun ω => (aux_sym_217 q m Δ ω.2.2, auxDef_1106 q (σ.n q + lift Δ + aux_sym_217 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - logDef_12 K₁ < (logDef_12 K₁ + aux_sym_2985) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (logDef_12 K₁ + aux_sym_2985) / ε := div_nonneg (by linarith) hε.le
    linarith

end AuxNs3019.AuxNs6261.NumberFieldLogNs2
