module

public import Proofs.Matrix.MatrixEuclideanTendstoLe3
import Proofs.Matrix.MatrixTendstoEventually19
import Proofs.Matrix.MatrixOptionEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.ConvexMatrixNs

theorem tendsto_nhds_exists_of_convex_lem_2 {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → aux_sym_340 A) (β : κ → ℝ) (a : ι → aux_sym_340 A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def aux_sym_2918 (η : ℝ) : aux_sym_10314 :=
  aux_sym_5631 1 (fun k => ((b k).aux_sym_226 η).up (-β k)) (fun i => ((a i).aux_sym_226 η).up (α i)) m

def auxDef_9136 (η : ℝ) : (aux_sym_5631 1 b a m).V → AuxNs119 := (aux_sym_2918 b β a α m η).y

def auxDef_6624 (η : ℝ) : ∀ v, (aux_sym_5631 1 b a m).X v → ℝ := (aux_sym_2918 b β a α m η).wt

theorem aux_lem_1140 (η : ℝ) :
    aux_sym_2918 b β a α m η =
      (aux_sym_5631 1 b a m).aux_sym_5931 (auxDef_9136 b β a α m η) (auxDef_6624 b β a α m η) (aux_sym_5631 1 b a m).aux_sym_6643 := rfl

theorem aux_eq_lem_8905 (x y θ : ℝ) :
    auxDef_9136 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • auxDef_9136 b β a α m x + θ • auxDef_9136 b β a α m y := by
  funext v
  change auxDef_9136 b β a α m _ v = (1 - θ) • auxDef_9136 b β a α m x v + θ • auxDef_9136 b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [auxDef_9136, aux_sym_2918, aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739, aux_sym_340.up, aux_sym_340.aux_sym_226, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem aux_eq_lem_1245 (x y θ : ℝ) :
    auxDef_6624 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • auxDef_6624 b β a α m x + θ • auxDef_6624 b β a α m y := by
  funext v o
  change auxDef_6624 b β a α m _ v o = (1 - θ) * auxDef_6624 b β a α m x v o + θ * auxDef_6624 b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [auxDef_6624, aux_sym_2918, aux_sym_5631, aux_sym_307, aux_sym_10314.up, aux_sym_340.aux_sym_7739, aux_sym_340.up, aux_sym_340.aux_sym_226, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem aux_le_lem_3789 (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (aux_sym_2918 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (aux_sym_2918 b β a α m x).ex F 1 + θ * (aux_sym_2918 b β a α m y).ex F 1 := by
  have h := aux_sym_10314.aux_le_lem_3174 F (aux_sym_5631 1 b a m) (auxDef_9136 b β a α m x) (auxDef_9136 b β a α m y)
    (auxDef_6624 b β a α m x) (auxDef_6624 b β a α m y) (aux_sym_5631 1 b a m).aux_sym_6643 (aux_sym_5631 1 b a m).aux_sym_6643 hθ one_pos
  rw [← aux_eq_lem_8905, ← aux_eq_lem_1245, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (aux_sym_10314.aux_le_lem_863 ..)
    (aux_sym_10314.aux_le_lem_863 ..) (sub_add_cancel 1 θ))

theorem aux_lem_14041 (hF : F.AuxNs5223) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (aux_sym_5631 s (fun k => ((b k).aux_sym_226 δ).up (-(s * β k)))
      (fun i => ((a i).aux_sym_226 δ).up (s * α i)) m).ex F s =
      (aux_sym_2918 b β a α m (δ / s)).ex F 1 := by
  have h := of_matrix_lem_246 F hF hs 1 1 (fun k => ((b k).aux_sym_226 (δ / s)).up (-β k))
    (fun i => ((a i).aux_sym_226 (δ / s)).up (α i)) m
  simp only [MatrixNs2.aux_eq_lem_8985, MatrixNs2.aux_eq_lem_7332, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem exp_sum_le_lem_21 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).aux_sym_6549 ≤ R)
    (ha : ∀ i, (a i).aux_sym_6549 ≤ R) (hB : ∀ k i, (aux_sym_352 1 ((b k).aux_sym_226 η) ((a i).aux_sym_226 η)).ex F 1 ≤ B) :
    (aux_sym_2918 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [aux_sym_10314.aux_eq_lem_2041 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (aux_sym_10314.aux_le_lem_863 ..) ((sum_le_of_matrix_lem_9 F zero_le_one
    (fun k => ((b k).aux_sym_226 η).up (-β k)) (fun i => ((a i).aux_sym_226 η).up (α i)) m
    (fun k => (aux_sym_340.aux_eq_lem_4988 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (aux_sym_340.aux_le_lem_8747 _) hη.2).trans (hb k)))
    (fun i => (aux_sym_340.aux_eq_lem_4988 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (aux_sym_340.aux_le_lem_8747 _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← aux_eq_lem_8255, exp_of_matrix_lem_3, aux_eq_lem_8255, aux_sym_10314.aux_eq_lem_2041 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (aux_sym_10314.aux_le_lem_863 ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end aux_sym_4249.AuxNs65.ConvexMatrixNs
