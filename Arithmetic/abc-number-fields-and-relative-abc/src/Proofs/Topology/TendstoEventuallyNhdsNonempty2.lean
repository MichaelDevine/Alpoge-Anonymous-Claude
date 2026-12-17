module

public import Proofs.Matrix.MatrixTendstoEventually6
public import Proofs.Matrix.MatrixTendstoEventuallyLe4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5271

variable {F : Flat} {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} {j : ℕ}

theorem eventually_filter_nonempty_of_finset_lem (I : Finset auxDef_9505) : ∀ᶠ j in (aux_sym_265 : Filter ℕ), Nonempty (aux_sym_8238 I j) :=
  ((eventually_ge_atTop #I).mono fun _ => aux_sym_8238.aux_nonempty_lem).filter_mono Nat.hyperfilter_le_atTop

theorem aux_ne_zero_lem_467 [Nonempty (aux_sym_8238 I j)] (x : aux_sym_1917 auxDef_9505) : ∃ ω, (aux_sym_10296 I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (aux_sym_8238 I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (aux_sym_10296 I j x).T ω (Option.rec ω fun e => ω.aux_sym_5829 (x e)) = 0 := congrFun h _
  simp [aux_sym_10296, aux_sym_10393] at h1

theorem tendsto_nhds_of_finset_lem_4 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((aux_sym_10296 I j x).aux_sym_226 a).aux_sym_6549) atTop (𝓝 0) := by
  simpa only [aux_sym_340.aux_eq_lem_4988 _ ha, mul_zero] using (tendsto_nhds_of_finset_lem_9 I x).const_mul a

theorem tendsto_nhds_lem_292 (hF : F.AuxNs5223) (hx : x.AuxNs392) (aux_sym_6589 : TendstoNhdsExpStruct F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (aux_sym_352 s (aux_sym_340.aux_decl_189 _) ((aux_sym_10296 I j x).aux_sym_226 (s * a))).ex F s) aux_sym_265
      (𝓝 (Real.exp (a ^ 2 * aux_sym_9948 I x ^ 2 / 2))) := by
  refine (aux_sym_6589.one a ha).congr fun j => ?_
  have h := aux_sym_10314.aux_eq_lem_1475 F (G := 1) hF (aux_sym_352 1 (aux_sym_340.aux_decl_189 _) ((aux_sym_10296 I j x).aux_sym_226 a)) hs
  rw [← aux_eq_lem_9794, aux_eq_lem_10924, aux_eq_lem_7332, mul_one] at h
  rw [h]
  exact le_antisymm (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (aux_sym_340.aux_sym_7606.aux_sym_169 _) (aux_lem_27322 hx ha).1) one_pos)
    (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (aux_lem_9262 (aux_sym_340.aux_sym_7606.aux_sym_169 _) (aux_lem_27322 hx ha).2) one_pos)

theorem tendsto_nhds_lem_245 (hF : F.AuxNs5223) (hx : x.AuxNs392) (aux_sym_6589 : TendstoNhdsExpStruct F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (aux_sym_352 s (aux_sym_340.aux_decl_189 _) ((aux_sym_10296 I j x).aux_sym_226 (s * a))).aux_sym_9299 F) aux_sym_265
      (𝓝 (s * (a ^ 2 * aux_sym_9948 I x ^ 2 / 2))) := by
  have h := ((tendsto_nhds_lem_292 hF hx aux_sym_6589 hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((eventually_filter_nonempty_of_finset_lem I).mono fun j hj => ?_)
  beta_reduce
  rw [aux_eq_lem_10596 F (aux_ne_zero_lem_138 s (by exact aux_ne_zero_lem_467 x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendsto_nhds_lem_158 (hF : F.AuxNs5223) (hx : x.AuxNs392) (aux_sym_6589 : TendstoNhdsExpStruct F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (auxDef_11929 s ((aux_sym_10296 I j x).aux_sym_226 (s * a)) (s * β)).ex F s) aux_sym_265
      (𝓝 (auxDef_10958 (a * aux_sym_9948 I x) β 0)) := by
  refine (aux_sym_6589.two a ha β).congr fun j => ?_
  have h := of_matrix_lem_246 F hF hs 1 1 (fun _ : Unit => aux_sym_340.aux_decl_189 _)
    (fun o : Bool => if o then ((aux_sym_10296 I j x).aux_sym_226 a).up β else aux_sym_340.aux_decl_189 _) fun _ _ => 1
  simp only [apply_ite (aux_sym_340.aux_sym_226 · s), aux_eq_lem_10924, aux_eq_lem_13420, aux_eq_lem_7332, mul_one] at h
  rw [auxDef_11929, h]
  refine le_antisymm (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun _ => aux_sym_340.aux_sym_7606.aux_sym_169 _) (fun o => ?_) _) one_pos)
    (aux_sym_10314.aux_sym_7606.aux_lem_7908 F (of_matrix_lem_235 (fun _ => aux_sym_340.aux_sym_7606.aux_sym_169 _) (fun o => ?_) _) one_pos)
  · cases o
    · exact aux_sym_340.aux_sym_7606.aux_sym_169 _
    · exact (aux_lem_27322 hx ha).1.up le_rfl
  · cases o
    · exact aux_sym_340.aux_sym_7606.aux_sym_169 _
    · exact (aux_lem_27322 hx ha).2.up le_rfl

end aux_sym_4249.AuxNs65.AuxNs5271
