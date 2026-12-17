import Mathlib
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.Matrix.MatrixDetTraceLe15
import Proofs.Norm.NormLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 aux_sym_6671.L Matrix

theorem aux_lem_18758 {n : ℕ} {U : aux_sym_5898 n} {X X' : ℕ} (h : aux_sym_2902.AuxNs4273 U X) (l : X ≤ X') : aux_sym_2902.AuxNs4273 U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem aux_le_lem_2643 {R c : ℕ} (B : aux_sym_6058 R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [AuxNs4961.aux_eq_lem_3028 (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (AuxNs4961.aux_le_lem_8047 (by norm_num))
  exact (AuxNs4961.aux_sym_9569 B p hc).trans (AuxNs4961.aux_le_lem_8047 (by norm_num))

theorem prod_eq_lem_114 {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem aux_lem_15508 : auxDef_2683 := by
  intro D R z hB hn hz hab
  have h_step_48192 : auxDef_6426 ℂ R (aux_sym_135 z) := fun j => by
    have h0 : aux_sym_1701 R (z j.1) := hz (j.1, ())
    exact aux_sym_4729.K.AuxNs6209.aux_sym_2284 Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := aux_sym_4729.K.AuxNs366.aux_lem_5573 (Fin D.n) R {aux_sym_135 z} hB (by simpa using hn) (by
    rintro l rfl
    exact h_step_48192)
  let aux_sym_1601 : Set (aux_sym_3583 D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : aux_sym_5898 D.n, ∀ w, w ∈ T ↔ ∀ a ∈ aux_sym_1601, aux_sym_7755 a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ aux_sym_1601, aux_sym_2902.aux_sym_5562.aux_decl_262 (aux_sym_7755 a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have h_step_26491 : aux_sym_2902.aux_sym_5562.AuxNs200 T (A 1 R) := ⟨aux_sym_1601, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := aux_sym_2902.aux_sym_5562.aux_lem_2913 hB hn
  have aux_sym_2720 := hk T (A 1 R) h_step_26491
  have h_step_9745 : z ∈ aux_sym_4713 (D.aux_decl_364 z) := aux_iff_lem_1676.2 fun _ h => h.2
  have hTm : T ≤ D.aux_decl_364 z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : aux_sym_3583 D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.aux_decl_364 z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : aux_sym_4713 (D.aux_decl_364 z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (aux_sym_8218 r)) := aux_lem_31391.2 fun u hu => by
      show aux_sym_8218 r ⬝ᵥ aux_sym_8218 u = 0
      have h1 : aux_sym_8218 r ⬝ᵥ aux_sym_8218 u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [aux_sym_8218, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have h_step_28515 : aux_sym_8218 r ⬝ᵥ z = 0 := hW h_step_9745
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using prod_eq_lem_114 r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({aux_sym_135 z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((aux_sym_8218 r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [h_step_28515, Complex.ofReal_zero]
      have h3 : aux_sym_135 z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((aux_sym_8218 r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [aux_sym_135, aux_sym_8218, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have aux_sym_446 := hL _ hxU hden
    have aux_sym_10106 : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ aux_sym_446
      · intro s hs
        obtain ⟨hsU, aux_sym_4074⟩ := hs
        have hsa : s = aux_sym_7755 (fun i => (s i).num) := funext fun i => by
          simp only [aux_sym_7755]
          exact ((Rat.den_eq_one_iff _).1 (aux_sym_4074 i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [aux_sym_135, dotProduct] using hsU (aux_sym_135 z) rfl
        have ha : (fun i => (s i).num) ∈ aux_sym_1601 := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (aux_sym_4074 i).2
            rw [← (Rat.den_eq_one_iff _).1 (aux_sym_4074 i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (aux_sym_4074 i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at aux_sym_10106
    exact f1 ((mul_eq_zero.1 aux_sym_10106).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.aux_sym_1508 (D.aux_decl_364 z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have h_step_36618 : z ∈ aux_sym_4713 T := aux_lem_33201.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc aux_sym_7755 a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [aux_sym_7755, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.aux_decl_364 z = T := le_antisymm (sInf_le ⟨hsub, h_step_36618⟩) hTm
  rw [e]
  exact aux_lem_18758 aux_sym_2720 (aux_le_lem_2643 hB hc)

end aux_sym_4729.AuxNs4685
