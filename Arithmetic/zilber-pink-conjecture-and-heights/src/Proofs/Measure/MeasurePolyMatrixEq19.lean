module
public import Proofs.Measure.MeasurePolyFilterEq6
public import Proofs.Measure.MeasurePolyTendstoEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs6303
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_10964 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) :
    aux_sym_8690.hom φ hφ (aux_sym_8690.gen Λ f 𝔟 h) = aux_sym_8690.gen Λ f (𝔟.hom φ) ((𝔟.aux_iff_lem_2053 φ hφ).2.1.2 h) :=
  aux_sym_8690.ext fun _ => (𝔟.aux_eq_lem_14799 φ hφ _).symm

section h_step_42693
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem aux_eq_lem_2978 (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.aux_sym_196 f (γ • s) = γ' • Λ.aux_sym_196 f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem aux_eq_lem_4641 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.aux_sym_196 f (γ • s) = γ' • Λ.aux_sym_196 f s) (𝔟 : AuxNs4727 M)
    (h : 𝔟.AuxNs586) : aux_sym_8690.aux_sym_1354 γ (aux_sym_8690.gen Λ f 𝔟 h) = aux_sym_8690.gen Λ f (𝔟.aux_sym_1354 γ') ((𝔟.aux_iff_lem_93 γ').2.1.2 h) := by
  refine aux_sym_8690.ext fun t => ?_
  show 𝔟.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f (γ • t))) = (𝔟.aux_sym_1354 γ').aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f t))
  obtain ⟨a, ha, e⟩ := aux_sym_2531 γ' (Λ.aux_sym_196 f t)
  rw [hγ, AuxNs4727.aux_eq_lem_2935, e, AuxNs4727.aux_eq_lem_6979 _ _ ha]
end h_step_42693

omit [Infinite K] in
theorem aux_ne_zero_lem_371 (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c c' : AuxNs66 M} {F F' : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

theorem aux_sym_10934 (x : aux_sym_8690 Λ M) : aux_sym_6440.AuxNs6352 c.z c.z' (F x) := by
  refine c.aux_sym_2786.aux_subset_lem_98.2.2.2.2 (show F x ∈ AuxStruct315.aux_decl_224 _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := aux_mem_lem_540 j x ε hε
  refine ⟨_, ?_, (hF.aux_le_lem_9037 _ _).trans_lt hy⟩
  have hk := AuxNs4727.aux_lem_4314 (g := aux_sym_439 (Λ.aux_sym_196 (j + i) s)) (aux_sym_8781 _) 𝔟 (c.smul (Λ.q ^ i))
  rw [nnreal_eq_lem_84, nnreal_eq_lem_22] at hk
  unfold aux_sym_6440.AuxNs6352 at hk
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add] at hk
  show aux_sym_6440.AuxNs6352 c.z c.z' (F (aux_sym_8690.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast aux_ne_zero_lem_371 i)

theorem aux_sym_256 (hz : c.z = 0) (x : aux_sym_8690 Λ M) : F x = x.1 s :=
  aux_eq_lem_7384 j F.monotone (fun _ _ h => h s) hF.val (fun y => aux_sym_8690.aux_sym_4922 s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.auxDef_6872 (aux_sym_439 (Λ.aux_sym_196 (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 (j + i) s))
    rw [AuxNs4727.aux_lem_27911 (aux_sym_8781 _) _ _ (by rw [nnreal_eq_lem_84, hz, aux_sym_10020.eq_zero_of_nnreal_lem])]
    rcases aux_sym_6708 (Λ.aux_sym_196 (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (aux_sym_283 _), AuxNs4727.aux_eq_lem_6979 _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem aux_decl_289 : AuxNs5311 (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (aux_eq_lem_5363 𝔟 (by rw [aux_eq_lem_13130, pow_succ]) (by rw [aux_eq_lem_3884, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.aux_sym_366 m) (hz' : c'.z' = c.z'.aux_sym_366 (-m)) : AuxNs5311 j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (AuxNs4727.aux_eq_lem_9110 (g := aux_sym_439 (Λ.aux_sym_196 (j + i) s)) (aux_sym_8781 _) 𝔟 (c.smul (Λ.q ^ i)) (aux_sym_8781 _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [nnreal_eq_lem_84, nnreal_eq_lem_84, hz, aux_eq_lem_442 (aux_ne_zero_lem_371 i)]; congr 1; push_cast; ring
    · rw [nnreal_eq_lem_22, nnreal_eq_lem_22, hz', aux_eq_lem_442 (aux_ne_zero_lem_371 i)]; congr 1; push_cast; ring

theorem aux_lem_392 (hF' : AuxNs5311 j s c F') (x : aux_sym_8690 Λ M) : F x = F' x :=
  aux_eq_lem_7384 j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem aux_sym_1354 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : AuxNs5311 j t c F') (e : s = γ • t) (x : aux_sym_8690 Λ M) :
    F' (aux_sym_8690.aux_sym_1354 γ x) = F x := by
  refine aux_eq_lem_7384 j (F'.monotone.comp (aux_sym_8690.aux_sym_1354 γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (aux_sym_8690.aux_eq_lem_6107 γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := aux_eq_lem_2978 (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [aux_eq_lem_4641 γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold aux_decl_576
  rw [hγ, aux_eq_lem_10616]

theorem hom {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {d : AuxNs66 N} {G : aux_sym_8690 Λ N →o N.Sub Unit}
    (hG : AuxNs5311 j s d G) (hz : d.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : d.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') (x : aux_sym_8690 Λ M) :
    G (aux_sym_8690.hom φ hφ x) = φ.app Unit (F x) := by
  refine aux_eq_lem_7384 j (G.monotone.comp (aux_sym_8690.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (aux_sym_8690.aux_lem_27178 φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [aux_eq_lem_10964 φ hφ, hG.gen, hF.gen]
  exact AuxNs4727.aux_eq_lem_7584 (aux_sym_8781 _) 𝔟 _ φ hφ _ (by rw [nnreal_eq_lem_84, nnreal_eq_lem_84, hz, aux_sym_3844.aux_sym_10195])
    (by rw [nnreal_eq_lem_22, nnreal_eq_lem_22, hz', aux_sym_3844.aux_sym_10195])

theorem aux_lem_20987 (hF' : AuxNs5311 j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, AuxNs55 A B (c.z.step a) ∧ AuxNs55 A B (c.z'.step a) ∧ AuxNs55 A B (c'.z.step a) ∧
      AuxNs55 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : aux_sym_8690 Λ M) :
    AuxStruct315.aux_decl_247 (F x) (F' x) ≤ 4 * aux_sym_3844.aux_sym_6360 B := by
  have key : ∀ y ∈ aux_sym_325 Λ M j, AuxStruct315.aux_decl_247 (F y) (F' y) ≤ 4 * aux_sym_3844.aux_sym_6360 B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_371 i
    rw [hF.gen, hF'.gen]
    refine AuxNs4727.aux_le_lem_8911 (aux_sym_8781 _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [nnreal_eq_lem_84, nnreal_eq_lem_22, aux_sym_6440.aux_sym_10291 hn]; exact hs _
    · simp only [nnreal_eq_lem_84, nnreal_eq_lem_22, aux_sym_6440.aux_sym_10291 hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := aux_mem_lem_540 j x (ε / 2) (half_pos hε)
  linarith [key y hy, AuxStruct315.aux_le_lem_7107 (F x) (F y) (F' x), AuxStruct315.aux_le_lem_7107 (F y) (F' y) (F' x),
    hF.aux_le_lem_9037 x y, hF'.aux_le_lem_9037 y x, AuxStruct315.aux_eq_lem_10867 y x]

end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
