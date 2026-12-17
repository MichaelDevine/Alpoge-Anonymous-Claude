module

public import Proofs.Euclidean.EuclideanDistFinsetDefs

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset auxDef_9505} {j : ℕ} {L : ℝ}

def finsetDef_299 (x : κ → aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) : finsetOptionDef κ E (aux_sym_8238 I j)
  | none => ⊥
  | some q => Setoid.ker (aux_sym_8238.aux_sym_5829 (x q.1 q.2))

def finsetProdDef_16 (R : finsetOptionDef κ E Ω) (x' : aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) : finsetOptionDef κ E (Ω × aux_sym_8238 I j) := fun q =>
  (R q).prod (finsetDef_299 (fun _ => x') I E j q)

theorem aux_iff_lem_283 {R : finsetOptionDef κ E Ω} {x' : aux_sym_1917 auxDef_9505} {q} {a b : Ω × aux_sym_8238 I j} :
    finsetProdDef_16 R x' I j q a b ↔ R q a.1 b.1 ∧ finsetDef_299 (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem log_card_le_lem_94 (hj : #I ≤ j) : aux_sym_2064 I j * aux_sym_197 j ^ 2 ≤ 2 * Real.log (Fintype.card (aux_decl_75 I)) := by
  have := aux_sym_8238.aux_nonempty_lem hj
  have h1 : Fintype.card (aux_sym_8238 I j) ≤ Fintype.card (aux_decl_75 I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : aux_sym_8238 I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : aux_sym_2064 I j ≤ 2 ^ j * Real.log (Fintype.card (aux_decl_75 I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [aux_sym_197, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : aux_sym_1917 auxDef_9505}

theorem log_lem_15 (he : AuxNs896 E n e) (hx : x'.AuxNs423) (hE : AuxNs6574 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : aux_sym_8238 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', finsetDef_299 (fun _ => x') I E j q ω ω' ↔
        ∀ k, optionDef_139 q ∈ aux_decl_925 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * aux_sym_197 j / 2 * Real.log (N k) = integralFinsetDef_2 x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → aux_sym_384 auxDef_9505 := Fin.snoc (α := fun _ => aux_sym_384 auxDef_9505) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have h_step_38577 : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ aux_sym_3124 I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := aux_lem_30523 hj Y h_step_38577 h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (aux_mem_lem_246 _))⟩
    · obtain ⟨α, rfl⟩ := he.aux_lem_426 ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (aux_iff_lem_1366 (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => aux_sym_9555 (Y m) I j) (by rw [hl, aux_eq_zero_lem_1922])
    rw [sum_of_finset_lem_2 hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem aux_sym_190.log_card_le_lem_116 (C : aux_sym_190 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : finsetOptionDef κ E Ω)
    (hC : AuxNs4902 C.φ j L) (he : AuxNs896 E n e) (hL : 0 < L) (hx : x'.AuxNs423) (hE : AuxNs6574 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.auxDef_140 (finsetProdDef_16 R x' I j) β = C.auxDef_140 R fun i => β i + γ) ∧ L * aux_sym_2064 I j + integralFinsetDef_2 x' I j ≤ γ ∧
      γ ≤ L * aux_sym_2064 I j + integralFinsetDef_2 x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (aux_decl_75 I)) / L := by
  have := aux_sym_8238.aux_nonempty_lem hj
  obtain ⟨N, fr, hfr, hA⟩ := log_lem_15 (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have aux_sym_5417 (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : aux_sym_2064 I j = ∑ k, Real.log (N k) := by
    rw [aux_sym_2064, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (aux_decl_925 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.aux_eq_lem_12427 (R' := fun q => (finsetProdDef_16 R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.log_sum_eq_of_finset_lem_6 R N hN _ (fun _ => aux_mem_lem_246 _) (fun q a b => aux_iff_lem_283.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.aux_le_lem_5085 he hL k).1 (aux_sym_5417 k)]
  · have h1 : ∑ k, C.φ.g (aux_decl_925 E (e k)) * Real.log (N k) ≤
        L * aux_sym_2064 I j + integralFinsetDef_2 x' I j + (e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L) * aux_sym_2064 I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.aux_le_lem_5085 he hL k).2 (aux_sym_5417 k)]
    have h2 := mul_le_mul_of_nonneg_left (log_card_le_lem_94 hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (aux_decl_75 I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (aux_decl_75 I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (aux_decl_75 I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * aux_sym_197 j) ^ 2 / (4 * L) * aux_sym_2064 I j =
        e (Fin.last n) ^ 2 / (4 * L) * (aux_sym_2064 I j * aux_sym_197 j ^ 2) := by ring
    linarith

end aux_sym_4249.AuxNs65.AuxNs1256
