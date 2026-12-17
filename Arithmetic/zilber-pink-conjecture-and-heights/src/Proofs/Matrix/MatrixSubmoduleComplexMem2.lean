import Proofs.Matrix.MatrixDetTraceLe12
import Proofs.Matrix.MatrixDetFinrankMem4

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2295
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.aux_sym_3000.Q (aux_lem_24486)
open aux_sym_6671.LT.A (B)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 aux_eq_lem_11509 aux_sym_8701)
open aux_sym_6671.AuxNs6498 (finrankDef_2 aux_decl_38)
open aux_sym_6671.Top.AuxNs5526 (linear_map_eq_of_matrix_lem_2)
variable {Φ : ℕ → ℕ} {S : aux_sym_10109}
theorem aux_sym_10948 {n : ℕ} {L : MatrixSumStruct n} {s t : Set (aux_sym_3583 n ℚ)} {V : aux_sym_5898 n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (aux_eq_lem_10312 (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (aux_eq_lem_10312 (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem aux_lem_25563 (g : aux_sym_4729.AuxStruct114 Φ) (sp : aux_sym_2902.auxDef_11408) (aux_sym_2 : aux_sym_4729.M.aux_sym_6966 Φ) (sub : aux_sym_4729.M.auxDef_4967 Φ) : aux_sym_4729.M.aux_sym_8992 (aux_sym_4729.aux_sym_8270 Φ) := fun D c 𝔱 R aux_sym_8675 => by
  have ch := g.aux_sym_78 aux_sym_8675.1.1
  have nR : D.n ≤ R := aux_sym_8675.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, aux_sym_8606 c 𝔱 W₀ ∧ ∀ W, aux_sym_8606 c 𝔱 W → W₀ ≤ W := ⟨sInf {W | aux_sym_8606 c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : aux_sym_5898 D.n := .span ℚ (aux_sym_7755 '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have aux_sym_1403 : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have aux_sym_1028 : ∀ b : ℕ, R ≤ b → ∀ x y : aux_sym_3583 D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (aux_sym_7755 x) *ᵥ aux_sym_7755 y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, aux_sym_4729.M.aux_le_lem_3408 (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (aux_sym_8675.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, aux_eq_lem_15824 x y⟩
  obtain ⟨k, l, st⟩ := aux_sym_4729.M.aux_sym_472 (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    aux_sym_1403 (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have aux_sym_5336 := g.pow R (a := 5) (c := k)
  have aux_sym_5555 := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have aux_sym_3657 := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st aux_sym_5555 aux_sym_3657
  obtain ⟨e, aux_sym_1889⟩ := aux_sym_2962.AuxNs4467.ex D
  have q : ∀ x : aux_sym_3583 D.n ℚ, e *ᵥ aux_sym_8218 x = 0 ↔ ∀ y ∈ D.X, aux_sym_8701 D y x := fun x =>
    ⟨fun h y m => by have := (aux_sym_1889.2 (aux_sym_8218 x)).2 y m; rwa [h, sub_zero] at this,
      fun h => aux_sym_2962.AuxNs4467.val aux_sym_1889 (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (aux_sym_3583 D.n ℤ), ∀ a, a ∈ W ↔ aux_sym_7755 a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have aux_sym_7392 := (aux_sym_4729.K.AuxNs366.aux_lem_5573 (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (aux_sym_2 D R e aux_sym_8675.1 aux_sym_1889).1 i j.1)).1
  have t : aux_sym_8606 c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [aux_eq_lem_15824]
      refine aux_sym_10948 ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (aux_sym_1028 b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (aux_sym_7392 (aux_sym_7755 a) ((aux_sym_4729.M.complex_iff_of_matrix_lem_5 e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = aux_sym_7755 y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine aux_sym_1403 ((g.aux_sym_7235 (j := 1)).trans aux_sym_3657) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((aux_sym_4729.M.complex_iff_of_matrix_lem_5 e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ aux_sym_4729.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, h_step_7904, φ, z, aux_sym_4565, -, s, -⟩ := sub D c 𝔱 R aux_sym_8675 U r
    obtain ⟨x, rfl⟩ := (aux_sym_4565.aux_sym_4565.2.2 x).1 v
    rw [aux_eq_lem_15824]
    refine aux_sym_10948 ?_ (aux_sym_8675.2.2.2 u) (aux_sym_4729.M.submodule_mem_of_matrix_lem_3 φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine aux_sym_1403 ((g.pow (Φ R) (a := Φ R) (c := 5)).trans aux_sym_3657) (aux_sym_1028 (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((aux_sym_4565.aux_sym_4565.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((aux_sym_4729.K.AuxNs366.aux_sym_1298 _ _ (aux_sym_4729.M.aux_lem_24355 (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, aux_sym_10007⟩ := gen sp aux_sym_8675.2.1
  let E : Matrix {a : aux_sym_3583 D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := aux_sym_4729.aux_sym_9913.aux_sym_14 (aux_sym_4729.aux_sym_9913.of_matrix_card_lem_6 (Fintype.card_fin D.n).le E)
  refine ⟨_, (aux_sym_4729.M.det_le_lem_4 g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 aux_sym_5555)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (aux_sym_4729.M.aux_sym_21 E f k (fun y h => funext fun j => ?_) i))⟩
  exact aux_sym_4729.M.aux_sym_1099 d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (aux_sym_10007 _ t j))

end aux_sym_6671.aux_sym_3000.aux_sym_2295
