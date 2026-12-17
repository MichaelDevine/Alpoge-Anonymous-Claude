module

public import Proofs.Euclidean.EuclideanDistFinsetDefs2

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset auxDef_9505} {j : ℕ} {L : ℝ}

def finsetDef_299 (x : κ → aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) : finsetOptionDef κ E (aux_sym_8238 I j)
  | none => ⊥
  | some q => Setoid.ker (aux_sym_8238.aux_sym_5829 (x q.1 q.2))

def finsetProdDef_16 (R : finsetOptionDef κ E Ω) (x' : aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) :
    finsetOptionDef κ E (Ω × aux_sym_8238 I j) := fun q =>
  (R q).prod (finsetDef_299 (fun _ => x') I E j q)

theorem log_card_le_lem_94 (hj : #I ≤ j) :
    aux_sym_2064 I j * aux_sym_197 j ^ 2 ≤ 2 * Real.log (Fintype.card (aux_decl_75 I)) := by
  have := aux_sym_8238.aux_nonempty_lem hj
  have hc : Fintype.card (aux_sym_8238 I j) ≤ Fintype.card (aux_decl_75 I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : aux_sym_8238 I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : aux_sym_2064 I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (aux_decl_75 I)) := by
    rw [aux_sym_2064, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [aux_sym_197, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc aux_sym_2064 I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : aux_sym_1917 auxDef_9505}

theorem log_lem_15 (he : AuxNs896 E n e) (hx : x'.AuxNs423) (hE : AuxNs6574 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : aux_sym_8238 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', finsetDef_299 (fun _ => x') I E j q ω ω' ↔
        ∀ k, optionDef_139 q ∈ aux_decl_925 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * aux_sym_197 j / 2 * Real.log (N k) = integralFinsetDef_2 x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → aux_sym_384 auxDef_9505 := Fin.snoc (fun k => x' (e k)) ⊤
  have h_step_31370 : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := aux_lem_30523 hj Y h_step_31370
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (aux_sym_8238 I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [optionDef_139, aux_mem_lem_246]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change aux_sym_8238.aux_sym_5829 (x' a) ω = aux_sym_8238.aux_sym_5829 (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [optionDef_139, aux_iff_lem_1366, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => aux_sym_9555 (Y m) I j) (by simp [Y, aux_eq_zero_lem_1922])
    rw [sum_of_finset_lem_2 ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem aux_sym_190.log_card_le_lem_116 (C : aux_sym_190 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : finsetOptionDef κ E Ω) (hC : AuxNs4902 C.φ j L) (he : AuxNs896 E n e) (hL : 0 < L) (hx : x'.AuxNs423)
    (hE : AuxNs6574 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.auxDef_140 (finsetProdDef_16 R x' I j) β = C.auxDef_140 R fun i => β i + γ) ∧
      L * aux_sym_2064 I j + integralFinsetDef_2 x' I j ≤ γ ∧
      γ ≤ L * aux_sym_2064 I j + integralFinsetDef_2 x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (aux_decl_75 I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := log_lem_15 (κ := κ) he hx hE hj
  have := aux_sym_8238.aux_nonempty_lem hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have aux_sym_5417 (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have h_step_2458 : aux_sym_2064 I j = ∑ k, Real.log (N k) := by
    rw [aux_sym_2064, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (aux_decl_925 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.aux_eq_lem_12427 ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (finsetProdDef_16 R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.log_sum_eq_of_finset_lem_6 R N hN _ (fun _ => aux_mem_lem_246 _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ finsetDef_299 (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [h_step_2458, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.aux_le_lem_5085 he hL k).1 (aux_sym_5417 k); linarith
  · have h1 : ∑ k, C.φ.g (aux_decl_925 E (e k)) * Real.log (N k) ≤
        L * aux_sym_2064 I j + integralFinsetDef_2 x' I j + (e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L) * aux_sym_2064 I j := by
      rw [h_step_2458, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.aux_le_lem_5085 he hL k).2 (aux_sym_5417 k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (log_card_le_lem_94 hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (aux_decl_75 I)))]

end aux_sym_4249.AuxNs65.AuxNs1256
