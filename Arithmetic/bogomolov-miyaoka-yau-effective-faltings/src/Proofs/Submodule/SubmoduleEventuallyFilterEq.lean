import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Filter

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

private lemma aux_eq_lem_13698 {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma aux_eq_lem_1724 (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : aux_sym_2191 X (n + 1)}

private lemma eq_of_eventually_lem_2 (hl : auxDef_10499) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 φ = b) : U.aux_sym_8850 φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold aux_sym_2191.aux_sym_8850
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma eventually_le_lem_5 (hl : AuxNs263) (hc : AuxNs4497) (hU : U.mvpolyEvalDef_9) {B : X → ℝ}
    (hB : U.AuxNs670 B) : ∀ᶠ L in aux_sym_51 n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.aux_decl_76 (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.aux_sym_377 + (U.aux_sym_215 L).aux_sym_327 B + (U.aux_sym_215 L).aux_sym_2928 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.aux_sym_5551 n X U B hU hB] with L hL hG m hm
  obtain ⟨aux_sym_2720, aux_sym_8921, -, -, h_step_31574, -⟩ := hL
  have h := congrFun (aux_eq_lem_13698 (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.aux_decl_76 (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.aux_sym_3234 X (U.aux_sym_215 L) B m aux_sym_2720 (h_step_31574 B hB) hm, aux_sym_8921]

private lemma eventually_eq_zero_lem (hl : AuxNs263) (hU : U.mvpolyEvalDef_9) :
    ∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.aux_sym_215 L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma eventually_eq_lem_38 (hl : AuxNs263) (hc : AuxNs4497) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) : ∃ b : ℝ, ∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := eventually_le_lem_5 hl hc hU ((hl.aux_sym_11016 (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.aux_decl_76 (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.aux_decl_76 ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [eventually_le_lem_5 hl hc hU hB, h0, eventually_eq_zero_lem hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, eventually_eq_zero_lem hl hU⟩
  | add φ ψ hφ hψ h_step_39568 h_step_14976 =>
    obtain ⟨b, hb⟩ := h_step_39568
    obtain ⟨b', hb'⟩ := h_step_14976
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨aux_sym_2720, -, -, -, -, h_step_6903, -⟩ := hL
    rw [(((hl.degree X (U.aux_sym_215 L) aux_sym_2720).2.2.2.2 φ (h_step_6903 φ hφ)).2.2.1 ψ (h_step_6903 ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨aux_sym_2720, -, -, -, -, h_step_6903, -⟩ := hL
    rw [((hl.degree X (U.aux_sym_215 L) aux_sym_2720).2.2.2.2 φ (h_step_6903 φ hφ)).2.1 a, h1]

theorem aux_lem_16823 : auxDef_2042 := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.AuxNs627 φ → ∀ᶠ L in aux_sym_51 n, (U.aux_sym_215 L).aux_sym_327 φ = U.aux_sym_8850 φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := eventually_eq_lem_38 hl hc hU hφ
    rwa [eq_of_eventually_lem_2 hl.line hb]
  have h_step_42306 := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply eq_of_eventually_lem_2 hl.line
    filter_upwards [key φ hφ, h_step_42306] with L h1 hL
    obtain ⟨aux_sym_2720, -, -, -, -, h_step_6903, -⟩ := hL
    rw [((hl.degree X (U.aux_sym_215 L) aux_sym_2720).2.2.2.2 φ (h_step_6903 φ hφ)).2.1 a, h1]
  · apply eq_of_eventually_lem_2 hl.line
    filter_upwards [key φ hφ, key ψ hψ, h_step_42306] with L h1 h2 hL
    obtain ⟨aux_sym_2720, -, -, -, -, h_step_6903, -⟩ := hL
    rw [(((hl.degree X (U.aux_sym_215 L) aux_sym_2720).2.2.2.2 φ (h_step_6903 φ hφ)).2.2.1 ψ (h_step_6903 ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and h_step_42306).exists
    obtain ⟨aux_sym_2720, -, -, -, h_step_31574, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.aux_sym_215 L) aux_sym_2720).2.2.2.1 B (h_step_31574 B hB)
  · obtain ⟨L, h1⟩ := (eventually_le_lem_5 hl hc hU hB).exists
    exact ((hd n _).1 U.aux_sym_377 ((U.aux_sym_215 L).aux_sym_327 B + (U.aux_sym_215 L).aux_sym_2928) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := eventually_le_lem_5 hl hc hU ((hl.aux_sym_11016 (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((eventually_le_lem_5 hl hc hU hB).and
      (h0.and ((eventually_eq_zero_lem hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.aux_decl_76 (B + (m : ℝ) • U.α)) : ℝ) - dim (U.aux_decl_76 ((m : ℝ) • U.α)))).1 0
      (U.aux_sym_8850 B) fun m hm => by
        rw [aux_eq_lem_1724, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end aux_sym_5167.aux_sym_7962.aux_sym_116
