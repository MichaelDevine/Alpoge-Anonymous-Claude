module
public import Proofs.Polynomial.PolyMatrixDetLe14

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)

private theorem aux_eq_lem_15231 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (aux_sym_3244 A) = aux_sym_3244 (M := N) fun j => φ.app Unit (A j) := by
  simp only [aux_sym_3244, ← Finset.inf_univ_eq_iInf, AuxStruct26.Hom.eq_of_finset_lem_359]
  exact Finset.inf_congr rfl fun j _ => φ.matrix_fld_24 _ _

private theorem i_sup_eq_lem_71 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, AuxStruct26.Hom.eq_of_finset_lem_314]

theorem aux_eq_lem_7584 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (c' : AuxNs66 N)
    (hz : c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') :
    (𝔟.hom φ).auxDef_6872 g c' = φ.app Unit (𝔟.auxDef_6872 g c) := by
  have hR : AuxNs2652 (aux_sym_3844.aux_decl_926 φ hφ c.z) c.R :=
    ⟨fun a => by simp only [aux_sym_3844.aux_eq_lem_13902, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [eq_of_det_lem_43 hg _ (c := ⟨_, _, c.R, aux_sym_3844.aux_lem_8935 φ hφ c.aux_sym_2786, hR⟩) hz hz', AuxNs4727.auxDef_6872,
      AuxNs4727.auxDef_6872, i_sup_eq_lem_71]
  refine iSup_congr fun j => ?_
  simp only [AuxNs4727.aux_decl_164, φ.aux_eq_lem_2067, φ.aux_sym_1511, φ.aux_sym_2216, aux_eq_lem_15231, AuxNs4727.eq_of_matrix_lem_504 _ φ hφ,
      aux_sym_3844.aux_eq_lem_13902]
end Hom

private theorem aux_lem_26212 {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    aux_sym_212 ((q : ℝ≥0) • z) k = aux_sym_212 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [aux_sym_212, aux_sym_212, aux_sym_6440.aux_sym_10291 (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem aux_eq_lem_538 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : aux_sym_47 M.W (aux_sym_357 K q r e) x j = x k := by
  rw [aux_sym_9294, Finset.sum_eq_single k (fun i _ hi => by
    simp [aux_sym_357, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [aux_sym_357, h]

private theorem mem_of_det_lem_3 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (AuxStruct302.pull q (𝔟.aux_sym_3864 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.aux_sym_3864 g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : AuxStruct302.pull q (𝔟.aux_sym_3864 g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← AuxNs4727.aux_eq_lem_2829 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [aux_sym_6670 hn]
  exact aux_eq_lem_538 x _ (f i) (by simp [hf])

theorem aux_lem_19983 (𝔟 : AuxNs4727 M) (c : AuxNs66 M) (Λ : AuxNs1460 K) (s : OnePoint K) :
    (𝔟.pull Λ).auxDef_6872 (aux_sym_439 s) (c.smul Λ.q) = 𝔟.auxDef_6872 (aux_sym_439 (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (aux_sym_439 t).det ≠ 0 := fun t => by simp [det_eq_lem_43]
  have hq := Λ.q_pos
  refine aux_sym_3844.aux_eq_lem_8229 ?_ (by rw [aux_eq_lem_5322 (hg _), aux_eq_lem_5322 (hg _), (𝔟.aux_lem_3952 Λ).1])
  rw [i_sup_eq_of_matrix_lem_2, i_sup_eq_of_matrix_lem_2]
  refine iSup_le fun j => Sub.aux_le_lem_9455 fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := aux_iff_lem_1234.1 hw.1
  have hs : w ∈ (aux_sym_212 ((Λ.q : ℝ≥0) • c.z') _).aux_sym_241 := hw.2
  have h1 := Sub.aux_lem_11169 (aux_le_lem_5037 _ _ _ j) hw.1
  dsimp only [AuxNs66.smul] at hxj hs h1
  rw [AuxNs4727.aux_eq_lem_2784] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [AuxNs66.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := mem_of_det_lem_3 (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have h_step_34372 : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.aux_lem_11169 (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.aux_iff_lem_830.2 ⟨aux_iff_lem_1234.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [AuxNs66.smul] at this
      rwa [aux_lem_26212 c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [h_step_34372]
      rwa [aux_lem_26212 c.int hq (c.R - j' + 1)] at hxj
    · rwa [aux_lem_26212 c.aux_sym_3811 hq (-(c.R - j'))] at hs
  ·
    rw [aux_lem_26212 c.int hq (c.R - j' - 1 + 1)] at h1
    rw [aux_lem_26212 c.aux_sym_3811 hq (-(c.R - j' - 1))] at hs
    exact aux_eq_zero_lem_322 h1 hs ▸ zero_mem _

end aux_sym_10033.AuxNs1315
end aux_sym_4249
