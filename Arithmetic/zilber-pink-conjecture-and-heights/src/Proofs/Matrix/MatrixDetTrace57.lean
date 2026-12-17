import Proofs.Matrix.MatrixTraceSubmodule15
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs3862
open Matrix Complex Filter Topology aux_sym_6671.L AuxNs1657 MatrixTraceNs8
variable {D : AuxStruct54} {n : Fin D.n → ℕ} (C : ∀ i, Fin (n i) → aux_sym_5046 D.n ℤ) {R S : Type} [CommRing R] [CommRing S]

def aux_sym_1056 (Θ : ∀ i, Fin (n i) → aux_sym_5046 D.n R) : aux_sym_5046 D.n R :=
  of fun k i => ∑ j, ∑ l, (C i j k l : R) * (ad D.L R (Pi.single l 1) * Θ i j).trace
theorem eq_of_ring_hom_lem_300 (f : R →+* S) (Θ) : f.mapMatrix (aux_sym_1056 C Θ) = aux_sym_1056 C fun i j => f.mapMatrix (Θ i j) := Matrix.ext fun k i => by
  simp only [aux_sym_1056, RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => congrArg _ ((AddMonoidHom.map_trace f _).trans ?_)
  rw [← aux_sym_9171 f, ← aux_eq_lem_10227]
  exact congrArg trace (map_mul f.mapMatrix _ _)
theorem eq_of_sum_lem_14 [Algebra ℚ R] {c : ∀ i, Fin (n i) → ℚ} {N T : ℕ} (aux_sym_3759 : 0 < N) (hC : ∀ i j, aux_sym_3395 ℚ (C i j) = (N * c i j) • (aux_sym_9261 D.L ℚ)⁻¹)
    {Θ : ∀ i, Fin (n i) → aux_sym_5046 D.n R} {v : aux_sym_5046 D.n R} (h : ∀ i, ∑ j, c i j • (N * T) • Θ i j = ad D.L R (v *ᵥ Pi.single i 1)) :
    T • aux_sym_1056 C Θ = v := by
  have k : aux_sym_3042 R (aux_sym_9261 D.L ℚ)⁻¹ * aux_sym_9261 D.L R = 1 := by
    rw [show aux_sym_9261 D.L R = aux_sym_3042 R (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm, ← map_mul,
      nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit, map_one]
  rw [← one_mul v, ← k, mul_assoc]
  ext a i
  rw [mul_apply, Matrix.smul_apply, aux_sym_1056, of_apply, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := trace_eq_lem_82 (L := D.L) (Pi.single l 1) (v *ᵥ Pi.single i 1)
  rw [single_one_dotProduct, mulVec_mulVec, mulVec_single_one, ← h] at this
  rw [show (aux_sym_9261 D.L R * v) l i = _ from this, Finset.mul_sum, trace_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_intCast (algebraMap ℚ R), show ((C i j a l : ℤ) : ℚ) = _ from congrFun₂ (hC i j) a l, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_natCast, Algebra.smul_def (c i j), nsmul_eq_mul,
    nsmul_eq_mul, show aux_sym_3042 R (aux_sym_9261 D.L ℚ)⁻¹ a l = algebraMap ℚ R ((aux_sym_9261 D.L ℚ)⁻¹ a l) from rfl]
  push_cast; ring
theorem eq_of_ring_hom_lem_141 (f : R →+* S) (a : aux_sym_3583 D.n ℤ) : f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a := funext fun _ => map_intCast f _

theorem aux_lem_23520 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_2926 : MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (el : nhdsNormExpDef) (fx : auxDef_10392) (aux_sym_8248 : algHomDef_153) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) : aux_sym_2206 := by
  intro D e he
  obtain ⟨V, t, s, sp⟩ := aux_sym_2926 D 3 three_pos dvd_rfl
  obtain ⟨π, h, aux_sym_5923⟩ := aux_decl_188 aux_sym_10256 aux_sym_2 aux_sym_8116 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (aux_sym_5923 (Pi.single i 1)))
  choose γ h_step_37974 h_step_44019 using fun i j => (g i j).2
  obtain ⟨⟨b, aux_sym_3389⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : (Σ i, Fin (n i)) × Fin D.n × Fin D.n => c p.1.1 p.1.2 * (aux_sym_9261 D.L ℚ)⁻¹ p.2.1 p.2.2
  choose z hz using hb
  have aux_sym_3759 : 0 < b.natAbs * b.natAbs := mul_self_pos.2 (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero aux_sym_3389))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, Fin (n i) → aux_sym_5046 D.n ℤ, ∀ i j, aux_sym_3395 ℚ (C i j) = ((b.natAbs * b.natAbs : ℕ) * c i j) • (aux_sym_9261 D.L ℚ)⁻¹ :=
    ⟨fun i j => of fun k l => b * z (⟨i, j⟩, k, l), fun i j => Matrix.ext fun k l => by
      have : ((z (⟨i, j⟩, k, l) : ℤ) : ℚ) = b • (c i j * (aux_sym_9261 D.L ℚ)⁻¹ k l) := hz _
      show ((b * z _ : ℤ) : ℚ) = _ * _
      rw [Int.cast_mul, this, ← Int.cast_natCast, Int.natAbs_mul_self, zsmul_eq_mul]; push_cast; ring⟩
  generalize b.natAbs * b.natAbs = N₀ at aux_sym_3759 hC
  refine ⟨N₀, aux_sym_3759, fun M ν M0 aux_sym_7414 T H => ?_⟩
  have aux_sym_8380 := mul_pos aux_sym_3759 M0
  have aux_sym_6445 : 3 ∣ N₀ * M := dvd_mul_of_dvd_right aux_sym_7414 _
  have gi : ∀ {A B : aux_sym_5046 D.n ℤ}, aux_sym_3395 ℚ A = aux_sym_3395 ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N aux_sym_3759 aux_sym_5246 γ m => (T.int N aux_sym_3759 aux_sym_5246 γ m).1
  have aux_sym_10729 : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.aux_sym_5807 3, ∀ β : aux_sym_5527 D.n, ν N (aux_sym_5088 γ) = aux_sym_5088 β → aux_sym_2711 N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [aux_iff_lem_1224, gi (d2.trans (map_mul (aux_sym_3395 ℚ) _ _).symm), map_mul, aux_sym_8451 d1, one_mul]
  have aux_sym_7296 : ∀ N, 0 < N → ∀ γ ∈ D.aux_sym_5807 3, ∃ t : aux_sym_5046 D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := H γ m
    have := aux_iff_lem_1224.1 (aux_sym_10729 _ _ (mul_pos aux_sym_8380 a) aux_sym_6445 (dvd_mul_right _ N) γ m _ aux_sym_6691)
    rw [Units.val_mul, map_mul, aux_sym_8451 aux_sym_8407, one_mul, ← aux_iff_lem_1224] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using aux_sym_7296
  obtain ⟨u, hu⟩ : ∃ u : ℕ → aux_sym_5046 D.n ℤ, ∀ N, u N = 1 + M • aux_sym_1056 C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [aux_iff_lem_1224, hu, hu, map_add, map_add, map_nsmul, map_nsmul, eq_of_ring_hom_lem_300, eq_of_ring_hom_lem_300]
    congr 3
    funext i j
    refine (aux_iff_lem_1224.1 fun k l => ?_).symm
    have := aux_sym_10729 _ _ (mul_pos aux_sym_8380 a) (aux_sym_6445.mul_right N) (mul_dvd_mul_left _ d) _ (h_step_37974 i j) _
      (hB _ (mul_pos aux_sym_8380 a') (aux_sym_6445.mul_right N) _ (h_step_37974 i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (h_step_37974 i j), hτ N' a _ (h_step_37974 i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 aux_sym_8380.ne') this
  have aux_sym_1305 : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_4629 aux_sym_2 aux_sym_8116 el fx aux_sym_8248 aux_sym_5655 aux_sym_1033 h t s aux_sym_5923 T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos aux_sym_8380 m.factorial_pos, aux_sym_6445.mul_right _⟩) fun N a => (aux_sym_1305 N a).mono fun m d => d.mul_left _
  have aux_sym_4648 : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_4731.mapMatrix (auxDef_7737 fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * aux_sym_3395 AuxStruct8 γ.1 := fun γ m =>
    (aux_sym_9490 _ ((el D).2.2.1 γ m) (aux_sym_7502.mapMatrix (auxDef_7737 _)) fun k => (hB _ (mul_pos aux_sym_8380 k.factorial_pos) (aux_sym_6445.mul_right _) γ m).symm).trans
      (congrArg _ (aux_eq_lem_14678 (algebraMap ℚ AuxStruct8) _))
  have sq : ∀ {A A' : aux_sym_5046 D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : aux_sym_4731.mapMatrix (auxDef_7737 fun m => u m.factorial) = w := by
    rw [show (auxDef_7737 fun m => u m.factorial) = 1 + M • aux_sym_1056 C fun i j => auxDef_7737 fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, eq_of_ring_hom_lem_300]; exact hu _, map_add, map_one, map_nsmul, eq_of_ring_hom_lem_300,
      eq_of_sum_lem_14 C aux_sym_3759 hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (aux_sym_3042 AuxStruct8) (hg i)
    rw [aux_sym_4224, ← aux_eq_lem_2050, aux_sym_9171, map_sum] at e1
    have e2 : (w - 1) * aux_sym_3042 AuxStruct8 π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at aux_sym_2416
      rw [sub_mul, one_mul, aux_sym_2416]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, aux_sym_6328]
    refine (aux_lem_14198 aux_sym_3055).mul_right_cancel ?_
    rw [sub_mul, ← aux_sym_3055.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (auxDef_7737 fun m => τ m.factorial (γ i j)) = (auxDef_7737 fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      aux_sym_3395 _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, aux_eq_lem_14678]; exact (hτ _ m.factorial_pos _ (h_step_37974 i j)).symm,
      map_sub, aux_eq_lem_14678, map_smul, ← h_step_44019, map_sub, map_one, show aux_sym_3042 AuxStruct8 (aux_sym_5088 (γ i j)) = _ from aux_eq_lem_14678 (algebraMap ℚ AuxStruct8) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, aux_sym_4648 _ (h_step_37974 i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (aux_sym_8374 N m).mapMatrix (auxDef_7737 fun m => u m.factorial) = aux_sym_3395 (ZMod N) (u N) :=
    (aux_sym_1305 N a).mono fun m d => (aux_iff_lem_1224.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β aux_sym_5246 k => ?_⟩
  · have := aux_sym_3055.2 (aux_sym_4731 ∘ Int.castRingHom _ ∘ x)
    rw [aux_eq_lem_2050, ← aux_eq_lem_10227 aux_sym_4731, ← aux_eq_lem_10227 aux_sym_4731, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (aux_sym_7167 this a)).exists
    rw [map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, ← aux_eq_lem_2050, a1, eq_of_ring_hom_lem_141] at a2
    rw [aux_iff_lem_1224, map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, ← aux_eq_lem_2050, a2]
  · have e1 : aux_sym_3042 AuxStruct8 π *ᵥ (aux_sym_4731 ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [eq_of_ring_hom_lem_141, ← eq_of_ring_hom_lem_141 (algebraMap ℚ AuxStruct8)]
      exact (aux_eq_lem_2050 _ _ _).trans ((congrArg (algebraMap ℚ AuxStruct8 ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (aux_sym_4731 ∘ Int.castRingHom _ ∘ x)) aux_sym_2416
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, aux_eq_lem_2050] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (aux_sym_3336 (congrFun this i) a)).exists
    have a3 := congrFun (aux_eq_lem_2050 (aux_sym_8374 N m) (auxDef_7737 fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, eq_of_ring_hom_lem_141, aux_eq_lem_2050] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (aux_sym_10576.aux_sym_9261 aux_sym_3055.2 (mul_nonsing_inv _ aux_sym_3055.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← aux_sym_4731.map_det, ← map_mul,
      show aux_sym_9261 D.L AuxStruct8 = (algebraMap ℚ AuxStruct8).mapMatrix (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ AuxStruct8) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (aux_sym_3336 (y := 1) ((((det_ne_zero_lem_7 D.mem).isUnit.map (algebraMap ℚ AuxStruct8)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one aux_sym_4731).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [aux_iff_lem_1224, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := aux_sym_4648 γ m
    rw [← aux_eq_lem_14678 aux_sym_4731, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((aux_sym_1305 N a).and f1).and (aux_sym_7167 this a)).exists
    rw [map_mul, map_mul, a1, aux_eq_lem_14678] at a2
    rw [aux_iff_lem_1224, map_mul, map_mul, ← a2, ← aux_iff_lem_1224.1 (aux_sym_10729 N _ (mul_pos aux_sym_8380 l.factorial_pos) aux_sym_5246 (a0.mul_left _) γ m β k)]
    rfl

end aux_sym_6671.aux_sym_2962.AuxNs3862
