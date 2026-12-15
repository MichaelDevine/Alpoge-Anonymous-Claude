module

public import Proofs.ConvexMeasure.ConvexMeasureNs1532ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticEq
public import Proofs.ConvexMeasure.CoreArithmeticNs96ConvexMeasure1184
public import Proofs.ConvexMeasure.TensorLiouvilleNs168ConvexMeasure276
public import Proofs.ConvexMeasure.CoreArithmeticNs2200AuxConvexMeasureExists
public import Proofs.ConvexMeasure.FilterComputableEq38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

theorem core_arithmetic_eq_lem_8506 : IsArtinGaloisExistsPred488 :=
  ConvexMeasureNs1532.convex_measure_eq_lem_7382 galois_eq_lem_4
    (CutOutInWeight.CoreArithmeticNs3244.core_arithmetic_eq_lem_24452 galois_eq_lem_4 (MatrixLinearNs28.convex_measure_eq_lem_6680 (Filter.filter' galois_eq_lem_4) galois_eq_lem_4))
    (TensorLiouvilleNs168.convex_measure_eq_lem_2348 galois_eq_lem_4 (CoreArithmeticNs2200.core_arithmetic_prop_lem_3928 galois_eq_lem_4))
    (CutOutInWeight.CoreArithmeticNs96.convex_measure_prop_lem_1184 galois_eq_lem_4 (MatrixLinearNs28.convex_measure_eq_lem_6680 (Filter.filter' galois_eq_lem_4) galois_eq_lem_4)
      (Filter.filter' galois_eq_lem_4))

end ArtinDedekindLSeries
