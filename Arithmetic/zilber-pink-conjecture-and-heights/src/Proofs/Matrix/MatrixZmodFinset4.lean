import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix54

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.U
open aux_sym_6671 aux_sym_6671.AuxStruct23 Matrix Set aux_sym_4729.U.aux_sym_3755 aux_sym_4729.K

theorem aux_lem_31136 (lv : F.aux_sym_3085) (D : AuxStruct54) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : AuxNs73 D.L D.y₀ (aux_sym_5807 D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => aux_decl_416 lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : aux_sym_5527 D.n =>
    auxDef_4889 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : aux_sym_5527 D.n, (auxDef_4889 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.aux_sym_5807 3 from k _ (Classical.epsilon_spec (p := fun t : aux_sym_5527 D.n => auxDef_4889 D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨aux_decl_416 lv (mul_mem (inv_mem (aux_mem_lem_1826 lv a)) (aux_mem_lem_1826 lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem aux_lem_20280 {n : ℕ} {L : MatrixSumStruct n} {J Γ} {c c' : ℕ → ℕ} (h : AuxNs6479 L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : AuxNs6479 L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem aux_le_lem_1490 {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem aux_lem_14892 {F : ℕ → ℕ} (g : AuxStruct114 F) (h : ∀ R, aux_sym_6058 R → F R ≤ ack 18 R) {a y : ℕ} (b : aux_sym_6058 a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => aux_sym_8270 F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : aux_sym_6058 (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (aux_sym_6872 g b').aux_sym_326 j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((aux_sym_6872 g b').aux_decl_289 j).trans_le ((h _ ((aux_sym_6872 g b').aux_sym_8675 j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem aux_lem_27367 (fx : aux_sym_3620.aux_sym_4831) (lv : F.aux_sym_3085) (sp : auxDef_10148) (aux_sym_407 : auxDef_9569) (aux_sym_3597 : auxDef_12621) : U.auxDef_6071 := fun aux_sym_8905 aux_sym_8235 aux_sym_2187 aux_sym_9982 mv F ok aux_sym_2765 n L J Γ s m aux_sym_10448 i => by
  have g := ok.aux_sym_8744.1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (aux_sym_6872 g b).aux_sym_326 i := fun i => le_self_add.trans ((aux_sym_6872 g b).up (Nat.zero_le i))
  have aux_sym_8008 : ∀ i, aux_sym_270 L ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨aux_sym_10448.1.trans (o i), fun a j k => (aux_sym_10448.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := ok.aux_sym_3129 n L _ b (aux_sym_8008 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D ((aux_sym_6872 g b).aux_sym_326 1) := ⟨(aux_sym_6872 g b).aux_sym_8675 1, aux_sym_8008 1, aux_sym_4350⟩
  have l : AuxNs34 3 ((aux_sym_6872 g b).aux_sym_326 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 ok.aux_sym_5355
  have up : ∀ j, F ((aux_sym_6872 g b).aux_sym_326 1) ≤ (aux_sym_6872 g b).aux_sym_326 (2 + j) := fun j => ((aux_sym_6872 g b).aux_decl_289 1).ge.trans (aux_sym_6872 g b).up
  have u0 := fun j => (ok.aux_sym_8744.1.aux_sym_1305 _).trans (up j)
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := N.nm D 3 _ sd l
  have : aux_sym_2733 (aux_sym_6872 g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : aux_sym_2733 (aux_sym_6872 g b) D.n 0 := ⟨(aux_sym_8008 0).1⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (A 27 ((aux_sym_6872 g b).aux_sym_326 2)) 5 := ⟨aux_sym_4865 g b 2 3 le_rfl⟩
  have aux_sym_1403 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.aux_eq_lem_11999 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.aux_sym_8744 D D α 0 3 3 _ sd sd l l a1 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := AuxNs893.A.AuxNs6861.mono ((AuxNs893.A.aux_lem_32065 fx aux_sym_1403 (δ := (aux_sym_6872 g b).aux_sym_326 6) (aux_sym_2835 ((aux_sym_6872 g b).aux_sym_8675 2) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) aux_sym_407 aux_sym_3597
    (aux_sym_4729.K.P.aux_lem_13039 gp (u0 0)) aux_sym_1403) (aux_sym_5 _ _ _) (aux_sym_5 _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (aux_sym_6872 g b).aux_sym_326 15) (by rw [AuxNs893.A.aux_sym_2730]; exact aux_sym_5 _ _ _)
  have f1 : Monotone fun d => aux_sym_8270 F (d + (aux_sym_6872 g b).aux_sym_326 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => aux_sym_8270 F (d + (aux_sym_6872 g b).aux_sym_326 1))^[3 * (aux_sym_6872 g b).aux_sym_326 15 + 9] (δ + (aux_sym_6872 g b).aux_sym_326 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, aux_sym_9368, aux_sym_9616⟩ := aux_sym_2765 D _ 3 _ sd (aux_sym_6833 D) l
  obtain ⟨aux_sym_2778, T, y2, h_step_28263⟩ := ((mv _ _ J m _ aux_sym_7167).1 Γ s id).1 i
  refine ((mv _ _ J m _ aux_sym_7167).1 Γ s _).2 (aux_lem_20280 (aux_sym_9982 _ _ _ D.mem _ Γ _ _ ((aux_sym_6872 g b).aux_sym_8675 15) (aux_lem_31136 lv D (aux_sym_5 _ _ _)) ⟨aux_sym_2778, T, y2.trans (o 15), h_step_28263⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (aux_sym_2187 D _ _ _ r θ ζ a ((aux_sym_6872 g b).aux_sym_8675 15)
      ⟨n1.trans (u0 13), aux_sym_6544.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, aux_sym_1186, aux_lem_27089 aux_sym_9071 (u0 13), aux_sym_9878⟩ (x1.trans (up 13)) f2 (G.of_complex_lem_343 aux_sym_9368 (up 13)) aux_sym_9616
      (aux_sym_8235 D _ _ _ ((aux_sym_6872 g b).aux_sym_8675 15) (aux_sym_5 _ _ _) dg f1 (fun x => (aux_sym_4136 g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (aux_sym_8905 F ok D _ _ sd (aux_sym_6833 D))))) fun δ => ?_)
  have b' : aux_sym_6058 (δ + s + 65536) := le_add_self
  have : aux_sym_2733 (aux_sym_6872 g b') ((aux_sym_6872 g b).aux_sym_326 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : aux_sym_2733 (aux_sym_6872 g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : aux_sym_2733 (aux_sym_6872 g b') (A 1 (δ + (aux_sym_6872 g b).aux_sym_326 15)) 17 := ⟨aux_sym_4865 g b' 16 1 (aux_sym_5 _ _ _)⟩
  refine (aux_le_lem_1490 (by omega) (aux_le_lem_1490 (by omega) (aux_lem_14892 g ok.aux_sym_8744.2 ((aux_sym_6872 g b).aux_sym_8675 1) ((aux_sym_5 (aux_sym_6872 g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((aux_sym_5 (aux_sym_6872 g b') _ 99).trans (G.aux_le_lem_10362 g ok.aux_sym_8744.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end aux_sym_4729.U
