module

public import Proofs.Measure.MeasurePolyFilterEq3
public import Proofs.Measure.MeasurePolyTendsto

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
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.aux_sym_196 f = OnePoint.map ψ := by rw [AuxNs1460.aux_sym_196, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem aux_eq_lem_4641 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.aux_sym_196 f (γ • s) = γ' • Λ.aux_sym_196 f s) (𝔟 : AuxNs4727 M)
    (h : 𝔟.AuxNs586) : aux_sym_8690.aux_sym_1354 γ (aux_sym_8690.gen Λ f 𝔟 h) = aux_sym_8690.gen Λ f (𝔟.aux_sym_1354 γ') ((𝔟.aux_iff_lem_93 γ').2.1.2 h) := aux_sym_8690.ext fun s => by
  change 𝔟.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f (γ • s))) = (𝔟.aux_sym_1354 γ').aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f s))
  obtain ⟨u, hu, e⟩ := aux_sym_2531 γ' (Λ.aux_sym_196 f s)
  rw [𝔟.aux_eq_lem_2935, e, 𝔟.aux_eq_lem_6979 _ hu, hγ]
end h_step_42693

omit [Infinite K] in
theorem aux_ne_zero_lem_371 (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace AuxNs5311
variable {j : ℕ} {s : OnePoint K} {c c' : AuxNs66 M} {F F' : aux_sym_8690 Λ M →o M.Sub Unit} (hF : AuxNs5311 j s c F)
include hF

theorem aux_sym_10934 (x : aux_sym_8690 Λ M) : aux_sym_6440.AuxNs6352 c.z c.z' (F x) := by
  refine c.aux_sym_2786.aux_subset_lem_98.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, aux_sym_3679⟩ := aux_mem_lem_540 j x ε hε
  refine ⟨_, ?_, (hF.aux_le_lem_9037 _ _).trans_lt aux_sym_3679⟩
  have aux_sym_4773 := 𝔟.aux_lem_4314 (aux_sym_8781 (Λ.aux_sym_196 (j + i) s)) (c.smul (Λ.q ^ i))
  rw [aux_sym_6440.AuxNs6352, nnreal_eq_lem_84, nnreal_eq_lem_22, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, mul_eq_zero] at aux_sym_4773
  rw [hF.gen]
  exact aux_sym_4773.resolve_left (by exact_mod_cast aux_ne_zero_lem_371 i)

theorem aux_sym_256 (hz : c.z = 0) (x : aux_sym_8690 Λ M) : F x = x.1 s := by
  refine aux_eq_lem_7384 j F.mono (aux_sym_8690.ev s).mono hF.val (aux_sym_8690.aux_sym_4922 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, aux_decl_576, 𝔟.aux_lem_27911 (aux_sym_8781 _) _ (by rw [nnreal_eq_lem_84, hz, aux_sym_10020.eq_zero_of_nnreal_lem])]
  change _ = 𝔟.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 (j + i) s))
  rcases aux_sym_6708 (Λ.aux_sym_196 (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.aux_eq_lem_6979 _ (neg_ne_zero.2 one_ne_zero)]

theorem aux_decl_289 : AuxNs5311 (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact aux_eq_lem_5363 _ (by rw [aux_eq_lem_13130, pow_add, pow_one, mul_comm]) (by rw [aux_eq_lem_3884, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.aux_sym_366 m) (hz' : c'.z' = c.z'.aux_sym_366 (-m)) : AuxNs5311 j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.aux_eq_lem_9110 (aux_sym_8781 _) _ (aux_sym_8781 _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [nnreal_eq_lem_84, nnreal_eq_lem_84, hz, aux_eq_lem_442 (aux_ne_zero_lem_371 i), Int.cast_mul, Int.cast_natCast]
  · rw [nnreal_eq_lem_22, nnreal_eq_lem_22, hz', aux_eq_lem_442 (aux_ne_zero_lem_371 i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem aux_lem_392 (hF' : AuxNs5311 j s c F') (x : aux_sym_8690 Λ M) : F x = F' x :=
  aux_eq_lem_7384 j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem aux_sym_1354 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : AuxNs5311 j t c F') (e : s = γ • t) (x : aux_sym_8690 Λ M) :
    F' (aux_sym_8690.aux_sym_1354 γ x) = F x := by
  refine aux_eq_lem_7384 j (F := fun x => F' (aux_sym_8690.aux_sym_1354 γ x)) (F'.mono.comp (aux_sym_8690.aux_sym_1354 γ).monotone) F.mono
    (fun x => (hF'.val _).trans (aux_sym_8690.aux_eq_lem_6107 γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := aux_eq_lem_2978 (Λ := Λ) γ (j + i)
  rw [aux_eq_lem_4641 γ hγ, hF'.gen, hF.gen, e, aux_decl_576, aux_decl_576, aux_eq_lem_10616, hγ]

theorem hom {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) {d : AuxNs66 N} {G : aux_sym_8690 Λ N →o N.Sub Unit}
    (hG : AuxNs5311 j s d G) (hz : d.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : d.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') (x : aux_sym_8690 Λ M) :
    G (aux_sym_8690.hom φ hφ x) = φ.app Unit (F x) := by
  refine aux_eq_lem_7384 j (L := N.Sub Unit) (F := fun x => G (aux_sym_8690.hom φ hφ x)) (G := fun x => φ.app Unit (F x))
    (G.mono.comp (aux_sym_8690.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (aux_sym_8690.aux_lem_27178 φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [aux_eq_lem_10964, hG.gen, hF.gen]
  refine 𝔟.aux_eq_lem_7584 (aux_sym_8781 _) _ φ hφ _ ?_ ?_
  · rw [nnreal_eq_lem_84, nnreal_eq_lem_84, hz, aux_sym_3844.aux_decl_926, aux_sym_3844.aux_decl_926, aux_sym_6440.eq_of_nnreal_lem_495]
  · rw [nnreal_eq_lem_22, nnreal_eq_lem_22, hz', aux_sym_3844.aux_decl_926, aux_sym_3844.aux_decl_926, aux_sym_6440.eq_of_nnreal_lem_495]

theorem aux_lem_20987 (hF' : AuxNs5311 j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, AuxNs55 A B (c.z.step a) ∧ AuxNs55 A B (c.z'.step a) ∧ AuxNs55 A B (c'.z.step a) ∧
      AuxNs55 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : aux_sym_8690 Λ M) :
    AuxStruct315.aux_decl_247 (F x) (F' x) ≤ 4 * aux_sym_3844.aux_sym_6360 B := by
  refine AuxStruct315.aux_le_lem_4960 (aux_mem_lem_540 j) (f := fun x => AuxStruct315.aux_decl_247 (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y aux_sym_3679 => ?_⟩) ?_ x
  · linarith [AuxStruct315.aux_le_lem_7107 (F x) (F y) (F' x), AuxStruct315.aux_le_lem_7107 (F y) (F' y) (F' x), hF.aux_le_lem_9037 x y,
      hF'.aux_le_lem_9037 y x, AuxStruct315.aux_eq_lem_10867 y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (aux_ne_zero_lem_371 i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.aux_le_lem_8911 (aux_sym_8781 _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [nnreal_eq_lem_84, nnreal_eq_lem_22, aux_sym_6440.aux_sym_10291 hq]
    exacts [hs _, he _]

end AuxNs5311

end aux_sym_10033.AuxNs6303
end aux_sym_4249
