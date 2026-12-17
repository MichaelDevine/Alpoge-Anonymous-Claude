import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Finsupp.CardFinsuppEqZero
set_option autoImplicit false

namespace aux_sym_7646.E
open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_7037

theorem AuxNs3086.small {s N d : ℕ} {K : Type} [Field K] {F : aux_sym_6570 s N K} (m : auxDef_4469 d F) {α : aux_sym_384 s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : aux_sym_384 s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem aux_lem_14876 : AuxStruct3 → AuxStruct338 → AuxNs3287 detCoeffDef → finrankCoeffDef_3 := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.fld_502
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have aux_sym_7635 : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have aux_sym_4725 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.fld_1204 _ _).2 aux_sym_7635 ((e.fld_1204 _ _).2 aux_sym_7635 i0).2.1).2.2.1
  have aux_sym_5959 : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.fld_1204 _ _).2 i0 ((e.fld_1204 _ _).2 (Computable.const 2) aux_sym_4725).2.1).1
  obtain ⟨u, aux_sym_1945, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, aux_sym_5959, fun _ => le_rfl⟩
  have aux_sym_6145 : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.fld_1204 _ _).2 (h1.comp aux_sym_1945) aux_sym_1945).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp aux_sym_6145, ?_⟩
  intro σ s N n d a b K _ _ F l _ aux_sym_3431 g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have h_step_32418 := ((o.fld_484 s N n d a b K F).2 ℂ φ).2 aux_sym_3431
  obtain ⟨G, h_step_37178, hG⟩ := o.fld_2015 s N n d a b ℂ _ h_step_32418
  obtain ⟨T, y, h_step_48776, aux_sym_2778, y2⟩ := AuxNs3086.aux_decl_376 d (fun b α => cond b (F.coeff α) ((aux_sym_6299 g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact AuxNs3086.small (((o.aux_sym_6299 s N K F).2.2.2.1 d aux_sym_3431.aux_sym_3079).1 g.val) m
    · exact AuxNs3086.small aux_sym_3431.aux_sym_3079 m)
  have h_step_46544 := h_step_48776.trans (AuxNs3086.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ aux_sym_6188 (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, aux_sym_3262, aux_sym_874⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, mvpolyMatrixSumDef_6 Y (aux_sym_3187 G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := h_step_32418.trans
    rw [← h_step_37178] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.aux_sym_6299 s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have aux_sym_838 : ∀ α, (aux_sym_3187 G).coeff α ∈ aux_sym_6188 (φ ∘ y) := fun α => by
    rw [← h_step_37178, coeff_map]
    exact en _ (aux_sym_2778 true α)
  have aux_sym_2364 : ∀ α, (aux_sym_6299 (g.val.map φ) (aux_sym_3187 G)).coeff α ∈ aux_sym_6188 (φ ∘ y) := fun α => by
    rw [← h_step_37178, ← ((o.aux_sym_6299 s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (aux_sym_2778 false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (aux_sym_874 p1 p2 aux_sym_838 aux_sym_2364 i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end aux_sym_7646.E
